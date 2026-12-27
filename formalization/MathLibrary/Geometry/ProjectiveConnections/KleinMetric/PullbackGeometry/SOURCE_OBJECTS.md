# #h-9a5d40b677c69532 Klein 度量与坐标联络

命题 #h-9cba31da5177ba7f（上叶双曲面的坐标映射）：单位上叶双曲面为 $\mathbb H^n=\{(y_0,y):-y_0^2+|y|^2=-1,\ y_0>0\}$。映射 $F:B^n\to\mathbb H^n$ 与它的逆分别是
$$
F(x)=\frac{(1,x)}{\sqrt{\rho(x)}},\qquad (y_0,y)\longmapsto y/y_0 .
$$

命题 #h-88fc9de3d4121eac（径向一形式）：由 Lorentz 内积诱导的球内度量称为 Klein 度量，记为 $g$。定义一形式
$$
\beta_x(u)=\frac{x\cdot u}{\rho(x)}=-\tfrac12\,d(\log\rho)_x(u).
$$

命题 #h-28ae181d7c5525c6（径向映射的导数）：**证明。** 设 $b=\rho^{-1/2}$，则 $D_u b=b\beta(u)$，且
$$
F_*v=b(0,v)+\beta(v)F .
$$

命题 #h-e45d6c97462d831e（Klein 度量公式）：**命题 2.2（Klein 坐标的联络差）。** 球内度量及其 Levi-Civita 联络满足
$$
g_x(u,v)=\frac{u\cdot v}{\rho}+
          \frac{(x\cdot u)(x\cdot v)}{\rho^2},\qquad

命题 #h-bbc7e2f6a7519fa0（投影后的坐标联络公式）：先取球内常向量场 $u,v$。对 $F_*v$ 沿 $u$ 求环境导数，并用 $b(0,v)=F_*v-\beta(v)F$，得到
$$
D^{\rm amb}_u(F_*v)
=\beta(u)F_*v+\beta(v)F_*u+
\bigl(D_u[\beta(v)]-\beta(u)\beta(v)\bigr)F .
$$
最后一项沿法向，前两项切向。因此拉回切向投影后，常向量场的协变导数就是 $\beta(u)v+\beta(v)u$。对一般向量场 $v$，再添上分量求导项 $D_uv$，得到联络公式。
