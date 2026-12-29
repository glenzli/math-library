# #h-3dc8c32671976c1c 嵌入曲面的正侧与负侧管体积

习题 #h-647df39624d3bc33（嵌入曲面的正侧与负侧管体积）：对 $\mathbb R^3$ 中的曲面，分别写出正侧和负侧短管体积。换法向以后，哪一个系数会在单侧公式里变号？

解答 #h-dc437b01d994ade0（对应 @h-647df39624d3bc33）：写 $H=\kappa_1+\kappa_2$、$K=\kappa_1\kappa_2$，则
$$
V_+=A\varepsilon+\frac{\varepsilon^2}{2}\int_M H\,dA+\frac{\varepsilon^3}{3}\int_M K\,dA,\qquad
V_-=A\varepsilon-\frac{\varepsilon^2}{2}\int_M H\,dA+\frac{\varepsilon^3}{3}\int_M K\,dA.
$$
换法向使两主曲率同时变号，$H$ 变号但 $K$ 不变；所以二次系数换号，一次和三次保持。
