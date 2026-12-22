# 第十三章　双曲垂足与双曲三角形的余弦律

Klein 圆盘把双曲直线画成欧氏直线段，但从一点向它作普通的欧氏垂线，通常会落错垂足。Poincaré 圆盘的角倒是可以直接量，最短路却常常是圆弧。要在这两个图之间不用猜，可以回到带内积的双曲面：投影到一条直线对应的平面，再把结果归一化，就能得到真正最近的点。相同的内积也把一个三角形的两条边与夹角变成第三边的公式。

## 13.1 在双曲面上沿单位方向走

沿用[第十一章](11_cross_ratio_and_the_klein_disk.md)及[第十二章](12_poincare_disk_and_half_plane_models.md)的 $\mathcal H$ 和 $L$。在 $P\in\mathcal H$，切空间为 $P^\perp=\{V:L(P,V)=0\}$。第十一章已经证明 $-L$ 在这里是正定内积。对切空间内的两个非零向量 $U,V$，夹角用
$$
\cos\alpha=\frac{-L(U,V)}{\sqrt{-L(U,U)}\sqrt{-L(V,V)}}
$$
定义。这个切向量长度与前章的距离微分一致：因 $L(P,Q)=1-\tfrac12 L(Q-P,Q-P)$，当 $Q$ 沿光滑曲线趋向 $P$ 时，距离的一阶速度就是 $\sqrt{-L(P',P')}$。

**命题 13.1（单位速度的双曲直线）。** 若 $V\in P^\perp$ 且 $L(V,V)=-1$，则
$$
\gamma(s)=\cosh s\,P+\sinh s\,V
$$
对所有 $s\in\mathbb R$ 属于 $\mathcal H$，且 $d(\gamma(s),\gamma(t))=|s-t|$。若 $Q\ne P$，令 $b=d(P,Q)>0$，则沿 $P$ 到 $Q$ 的初始单位切向量为
$$
V=\frac{Q-\cosh b\,P}{\sinh b}.
$$

**证明。** 用两个向量的正交性和平方值知 $L(\gamma,\gamma)=1$。第三坐标连续，且因该等式不能为零，在 $s=0$ 为正，故始终为正。任意两个参数的内积为 $\cosh s\cosh t-\sinh s\sinh t=\cosh(s-t)$，由距离公式及 $\cosh$ 在非负实数上的严格单调性，得 $|s-t|$。所写的 $V$ 由 $L(P,Q)=\cosh b$ 直接验证正交且平方为 $-1$，带回 $\gamma(b)=Q$。又整个曲线在 $P,V$ 张成的平面中，其 Klein 投影在连接 $P,Q$ 的同一条弦上，所以确是此前确定的测地线。$\square$

**推论 13.2（双曲中点）。** 两个双曲面点 $P,Q$ 的中点是
$$
\frac{P+Q}{\sqrt{2+2L(P,Q)}}.
$$

**证明。** 若 $P=Q$ 显然。否则将 $Q=\cosh b\,P+\sinh b\,V$ 代入分子，使用 $1+\cosh b=2\cosh^2(b/2)$ 与 $\sinh b=2\sinh(b/2)\cosh(b/2)$，归一化后恰得 $\gamma(b/2)$。$\square$

## 13.2 先作 Lorentz 投影，再归一化

任一 Klein 开弦可写成 $a\cdot k=b$，其中 $\|a\|>|b|$。令 $N=(a,b)/\sqrt{\|a\|^2-b^2}$，则 $L(N,N)=-1$，该直线在双曲面上就是 $\ell=\{R\in\mathcal H:L(R,N)=0\}$。

**定理 13.3（垂足与点线距离）。** 对 $P\in\mathcal H$，令 $\lambda=L(P,N)$，则最近点唯一，是
$$
Q=\frac{P+\lambda N}{\sqrt{1+\lambda^2}},
\qquad
d(P,\ell)=\operatorname{arsinh}|\lambda|.
$$
若 $P$ 不在直线上，$QP$ 在 $Q$ 处与 $\ell$ 正交。

**证明。** $L(P+\lambda N,N)=0$，平方值为 $1+\lambda^2$。沿 $P+s\lambda N$，$0\le s\le1$，平方值为 $1+(2s-s^2)\lambda^2>0$，因此第三坐标从正值出发不可能穿零。归一后 $Q\in\ell$。任一 $R\in\ell$ 都满足
$$
L(P,R)=\sqrt{1+\lambda^2}\,L(Q,R)\ge\sqrt{1+\lambda^2},
$$
因为 $L(Q,R)=\cosh d(Q,R)$，且只在 $Q=R$ 时等于 $1$。因此唯一最近点为 $Q$，距离由 $\cosh d=\sqrt{1+\lambda^2}$ 得到。若 $\lambda\ne0$，把 $P$ 写成 $\cosh d\,Q-\lambda N$，见 $QP$ 开始的单位切方向为 $-\operatorname{sgn}(\lambda)N$。而直线 $\ell$ 的切向量同时与 $Q,N$ 正交，于是两方向在切内积 $-L$ 下正交。$\square$

**例 13.4（Euclidean 垂足会落错）。** 在 Klein 圆盘中取点 $(0,1/2)$，向直线 $k_1=1/2$ 作垂线。有 $P=(0,1/\sqrt3,2/\sqrt3)$，$N=(2/\sqrt3,0,1/\sqrt3)$，故 $\lambda=2/3$。带入 $P+\lambda N$ 再取 Klein 投影，得到 $(1/2,3/8)$，而非欧氏垂足 $(1/2,1/2)$。到线的双曲距离为 $\operatorname{arsinh}(2/3)$。

## 13.3 从一角和两边算出第三边

**定理 13.5（双曲余弦律）。** 设三点 $P,Q,R$ 不共线，记边长 $a=d(Q,R),b=d(P,R),c=d(P,Q)$，在 $P$ 的夹角为 $\alpha$。则
$$
\cosh a=\cosh b\,\cosh c-\sinh b\,\sinh c\,\cos\alpha .
$$
特别地，若 $\alpha=\pi/2$，则 $\cosh a=\cosh b\,\cosh c$。

**证明。** 取从 $P$ 指向 $R,Q$ 的两个单位切向量 $U,V$。由命题 13.1，
$$
R=\cosh b\,P+\sinh b\,U,\qquad Q=\cosh c\,P+\sinh c\,V.
$$
展开 $L(Q,R)$，混合项因 $L(P,U)=L(P,V)=0$ 消去，$L(P,P)=1$，且 $L(U,V)=-\cos\alpha$。左边是 $\cosh a$，即得公式。$\square$

三边都很短时，$\cosh z$ 中第一个非常数项是 $z^2/2$，$\sinh z$ 的主导项为 $z$。所以普通余弦律是上式的低阶近似；斜边的双曲余弦恰为两个直角边双曲余弦的积，却不能把这条精确式换成长度平方相加。

## 习题

<div data-mb-exercise="ch13-ex01">

**练习 13.1（中点在图上不是坐标平均）。** 在 Klein 圆盘中取原点与 $(4/5,0)$。求双曲中点的 Klein 及 Poincaré 坐标，用中点公式和半径距离各核对一次。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2（同样的两条边，不同的夹角）。** 设 $\cosh b=5/3,\cosh c=5/4$。若夹角为直角，求 $\cosh a$；若已知 $\cosh a=19/12$，求夹角。用单位切向量的构造说明这两种数据都可实现。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3（在非坐标轴直线上找垂足）。** 取 Klein 点 $(1/2,-1/4)$，向直线 $k_1+k_2=1/2$ 求双曲垂足及距离。再换为点 $(0,0)$，比较两个垂足，并在后一情形给出距离。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4（离一条直线同样远的点）。** 在 Klein 圆盘中，给定 $R>0$，求到横轴双曲距离恰为 $R$ 的点组成的曲线方程，说明它为什么分成两条弧。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5（何时能近似用普通余弦律）。** 由定理 13.5 推出，当 $b+c\to0$ 时，
$$
a^2=b^2+c^2-2bc\cos\alpha+O((b+c)^4).
$$
说明误差界可独立于夹角，并在直角情形比较双曲斜边与欧氏斜边的首个非零差异。

</div>

[查看本章题解](SOLUTIONS.md#第十三章)
