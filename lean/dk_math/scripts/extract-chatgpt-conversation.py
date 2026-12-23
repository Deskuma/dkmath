#!/usr/bin/env python3
"""Extract visible text on the selected branch of a ChatGPT conversation export."""
import argparse
import json
from pathlib import Path
import sys


def extract(conversation, selected_node=None):
    mapping = conversation["mapping"]
    cursor = selected_node or conversation.get("current_node")
    if cursor is None:
        raise ValueError("No current_node. Select a node with --node.")
    chain = []
    seen = set()
    while cursor is not None:
        if cursor in seen:
            raise ValueError(f"Parent cycle at {cursor}")
        if cursor not in mapping:
            raise ValueError(f"Missing node {cursor}")
        seen.add(cursor)
        node = mapping[cursor]
        chain.append((cursor, node))
        cursor = node.get("parent")
    for index, (node_id, node) in enumerate(reversed(chain)):
        message = node.get("message") or {}
        role = message.get("author", {}).get("role")
        content = message.get("content") or {}
        metadata = message.get("metadata") or {}
        if role not in ("user", "assistant"):
            continue
        if metadata.get("is_visually_hidden_from_conversation"):
            continue
        if content.get("content_type") not in ("text", "multimodal_text"):
            continue
        parts = content.get("parts") or []
        text = "\n".join(part for part in parts if isinstance(part, str))
        if text.strip():
            yield index, role, message.get("id") or node_id, text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--node", help="Select a different conversation branch endpoint")
    parser.add_argument("--role", choices=("user", "assistant"), action="append")
    parser.add_argument("--output", "-o", type=Path, help="Write Markdown to this path")
    args = parser.parse_args()
    try:
        conversation = json.loads(args.source.read_text(encoding="utf-8"))
        result = []
        result.append(f"# {conversation.get('title', 'Conversation')}\n")
        result.append(f"cid: {conversation.get('conversation_id', 'unknown')}\n")
        for index, role, message_id, text in extract(conversation, args.node):
            if args.role and role not in args.role:
                continue
            result.append(f"\n## {index} {role} ({message_id})\n\n{text}\n")
        rendered = "\n".join(result)
        if args.output:
            args.output.write_text(rendered, encoding="utf-8")
        else:
            sys.stdout.write(rendered)
    except (KeyError, ValueError, OSError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
