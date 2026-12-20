# Same-origin binary assets

The CommonMark dictionary, bytecode payloads and several Wasm demos use
the same browser operations: fetch an asset, check HTTP success and read
its bytes. The generated `fetch_asset` operation accepts a path below the
adapter's directory. It refuses absolute URLs, traversal, query or
fragment syntax, and redirects. It delivers an owned ArrayBuffer handle
on success and an error handle on failure; release either handle after use.

This fixture checks a four-byte asset, 404, traversal and redirect. With
the pinned `CHARON`, `VETCH_EMITTER` and `VETCH_BROWSER_BINDGEN` set:

```sh
demo=$(mktemp -d)
cp tools/fixtures/browser-assets/{assets.rs,bindings.json,index.html} "$demo/"
"$VETCH_BROWSER_BINDGEN" "$demo/bindings.json" --rust-declarations "$demo/host_imports.rs"
python3 tools/build_demo.py "$demo/assets.rs" "$demo/assets.mjs" \
  --browser-bindings "$demo/bindings.json" --browser-output "$demo/host.mjs"
printf '\001\002\003\004' > "$demo/payload.bin"
```

Serve the directory from localhost, mapping `redirect.bin` to an HTTP
redirect to `payload.bin`. Chromium should show one valid receipt and
three refusals. This covers the generated browser adapter, not Lean proofs
or a change to the existing demo loaders.
