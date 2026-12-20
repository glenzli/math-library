import {
  createThreeViewport,
  CircleGeometry,
  CylinderGeometry,
  DoubleSide,
  Mesh,
  MeshBasicMaterial,
  RingGeometry,
  SphereGeometry,
  TorusGeometry,
  Vector3,
} from "@glenzli/markdown-book/three";
import { line } from "../common/three-geometry.js";
import { colors } from "./figures.js";
import { IMAGE_Z, PLANES, scanZ, visibleRoute } from "./model.js";

const axis = new Vector3(0, 1, 0);

export function mountSpatialView(element, signal) {
  const annotations = [];
  const projected = new Vector3();
  const view = createThreeViewport({
    element,
    signal,
    background: 0xf5f7f8,
    onRender({ camera }) {
      for (const { z, height, tag } of annotations) {
        projected.set(z, height, 0).project(camera);
        tag.hidden = Math.abs(projected.x) > 0.93 ||
          Math.abs(projected.y) > 0.94 || Math.abs(projected.z) >= 1;
        tag.style.left = ((projected.x + 1) * 50) + "%";
        tag.style.top = ((1 - projected.y) * 50) + "%";
      }
    },
  });
  const { scene, camera, controls } = view;
  function plane(geometry, z, color, opacity = 1) {
    const mesh = new Mesh(geometry, new MeshBasicMaterial({
      color,
      side: DoubleSide,
      transparent: opacity < 1,
      opacity,
      depthWrite: opacity === 1,
    }));
    mesh.position.x = z;
    mesh.rotateY(Math.PI / 2);
    scene.add(mesh);
    return mesh;
  }
  const irises = PLANES.map(({ z, radiusKey }, i) => ({
    radiusKey,
    plate: plane(new RingGeometry(1, 5.4, 96), z, colors[i], 0.23),
    rim: plane(new TorusGeometry(1, 0.065, 8, 96), z, colors[i]),
    radius: 1,
  }));
  plane(new CircleGeometry(5.4, 64), IMAGE_Z, 0x84929d, 0.24);
  plane(new TorusGeometry(5.4, 0.05, 8, 96), IMAGE_Z, 0x84929d);
  line(scene, [[scanZ(0), 0, 0], [IMAGE_Z, 0, 0]], 0x778690, 0.48);
  const labeledPlanes = [...PLANES, { z: IMAGE_Z, name: "近轴像面", below: true }];
  for (const { z, name, below } of labeledPlanes) {
    line(scene, [[z, -0.22, 0], [z, 0.22, 0]], 0x778690);
    const tag = document.createElement("span");
    tag.className = "ap-model-tag";
    tag.setAttribute("aria-hidden", "true");
    if (below) tag.dataset.below = "";
    tag.textContent = name;
    element.append(tag);
    annotations.push({ z, height: below ? -7.3 : 6.25, tag });
  }
  const rayGeometry = new CylinderGeometry(0.085, 0.085, 1, 8);
  const pointGeometry = new SphereGeometry(0.265, 12, 8);
  let drawables;
  function makeRay(probe) {
    const material = new MeshBasicMaterial({ color: probe.color });
    const segments = Array.from({ length: 4 }, () => {
      const segment = new Mesh(rayGeometry, material);
      scene.add(segment);
      return segment;
    });
    const marker = new Mesh(pointGeometry, material);
    scene.add(marker);
    return { segments, marker };
  }
  const start = new Vector3(), delta = new Vector3();
  function update(model, progress) {
    for (const iris of irises) {
      const radius = model[iris.radiusKey];
      if (radius === iris.radius) continue;
      iris.plate.geometry.dispose();
      iris.rim.geometry.dispose();
      iris.plate.geometry = new RingGeometry(radius, 5.4, 96);
      iris.rim.geometry = new TorusGeometry(radius, 0.065, 8, 96);
      iris.radius = radius;
    }
    drawables ??= model.probes.map(makeRay);
    const limit = scanZ(progress);
    model.probes.forEach((probe, i) => {
      const route = visibleRoute(probe.route, limit);
      const { segments, marker } = drawables[i];
      segments.forEach((segment, j) => {
        segment.visible = j + 1 < route.length;
        if (!segment.visible) return;
        start.set(...route[j]);
        delta.set(...route[j + 1]).sub(start);
        segment.position.copy(start).addScaledVector(delta, 0.5);
        segment.scale.y = delta.length();
        segment.quaternion.setFromUnitVectors(axis, delta.normalize());
      });
      const endpoint = probe.route.at(-1);
      marker.visible = limit >= endpoint[0];
      marker.position.set(...endpoint);
    });
    view.render();
  }
  function reset() {
    controls.target.set(30, 0, 0);
    camera.position.set(-32, 18, 38);
    controls.update();
    view.resize();
  }
  controls.minDistance = 8;
  controls.maxDistance = 200;
  reset();
  return {
    update,
    reset,
    resize: view.resize,
    dispose() {
      view.dispose();
      for (const { tag } of annotations) tag.remove();
    },
  };
}
