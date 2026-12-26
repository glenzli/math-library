# 第三章　矩形的谱重数与耗散排除条件

在正方形上，沿水平方向和沿竖直方向的同阶起伏可以有同一个 Laplace 特征值。把正方形改成长方形，即使面积没有变化，这两个起伏的对应特征值也会分开。有时其中一个仍落在增长区间，有时允许的起伏全部离开该区间。

本章先用矩形的余弦乘积算出这些差异。随后从另一个方向出发，找出仅凭反应和扩散矩阵就能排除所有区域模态增长的条件。其中等扩散是特征值的整体平移，对角加权耗散则给出一个统一的能量估计。

## 3.1 余弦乘积与特征值重数

在矩形 $\Omega=(0,L_x)\times(0,L_y)$ 上，每条边取 Neumann 条件。把两个一维谱相乘，得到
$$
\phi_{mn}(x,y)=\cos(m\pi x/L_x)\cos(n\pi y/L_y),\quad
s_{mn}=(m\pi/L_x)^2+(n\pi/L_y)^2,\qquad m,n\ge0.
$$
此处 $m,n$ 为整数。两个方向的一维余弦基各自完备，它们的张量积给出二维 $L^2$ 基。特征值为 $s$ 的空间子空间由所有满足 $s_{mn}=s$ 的指标对张成。不同指标对给不同的正交空间函数，即使特征值恰好相等。

如果 $s$ 落在第一章的增长区间，其矩阵 $J-sD$ 有恰一个正特征值。对每一个对应的空间基函数，乘以同一个非零的增长特征向量就给一个独立的增长方向。故一个重数为 $r$ 的空间特征值在该子空间内给出 $r$ 个独立的增长方向。时间增长率相同意味着任意线性组合都有同样的指数因子。在纯线性模型里，组合系数由初值决定。

## 3.2 等面积的正方形与长方形

继续用 $J_0,D_0$，因此 $s$ 需在 $(1/4,1/2)$ 内。对边长均为 $8\pi/5$ 的正方形，
$$
s_{mn}=\frac{25}{64}(m^2+n^2).
$$
最小正特征值 $25/64$ 命中增长区间，对应 $(1,0)$ 与 $(0,1)$ 两个指标。下一可能值为 $50/64>1/2$。因此有两个独立的增长方向，它们沿不同坐标方向起伏。

对同面积的矩形 $L_x=16\pi/5,L_y=4\pi/5$，任何 $n\ge1$ 都给 $s_{mn}\ge25/16>1/2$。当 $n=0$ 时，$m=1$ 过小，$m=2$ 给 $25/64$，$m\ge3$ 过大。这里只有 $(2,0)$ 一个增长方向。正方形和矩形具有同样的面积及同样的反应、扩散参数，但空间谱的重数不同。练习 3.2 给出另一个同面积矩形，其空间谱完全跳过增长区间。

## 3.3 等扩散与加权能量

**命题 3.1（排除指数增长的两种充分条件）。** 若 $J$ 的所有特征值实部均负，且 $D=d_*I$、$d_*>0$，则所有空间模态衰减。更一般地，设 $D$ 为正对角矩阵。若存在正对角矩阵 $P$ 和 $\eta>0$，使得
$$
J^{\mathsf T}P+PJ\ \preceq\ -2\eta P ,
$$
则每个模态 $z'=(J-sD)z$ 的加权范数满足
$$
|z(t)|_P\le \mathrm e^{-(\eta+s d_{\min})t}|z(0)|_P,\qquad
|z|_P=\sqrt{z^{\mathsf T}Pz}.
$$
记号 $\preceq$ 表示右侧减去左侧为半正定矩阵。

**证明。** 等扩散时，$J-sD=J-sd_*I$，故所有特征值都从 $J$ 的特征值平移 $-sd_*$，仍有严格负实部。对第二条，沿模态取 $\mathcal E(t)=z^{\mathsf T}Pz/2$，则
$$
\mathcal E'=\tfrac12 z^{\mathsf T}(J^{\mathsf T}P+PJ)z
              -\tfrac s2 z^{\mathsf T}(D^{\mathsf T}P+PD)z.
$$
因 $P,D$ 均为正对角矩阵，$D^{\mathsf T}P+PD=2PD\succeq2d_{\min}P$。代入假设得到 $\mathcal E'\le-2(\eta+s d_{\min})\mathcal E$。积分并取平方根，便得所写不等式。$\square$

当 $P=I$，这是反应矩阵的对称部分严格负定所给出的排除条件。对角权重还能覆盖某些欧氏能量不衰减的反应。例如
$$
J_*=\begin{pmatrix}-1&5\\-1&-2\end{pmatrix},\qquad P=\operatorname{diag}(1,5).
$$
对称部分 $(J_*+J_*^{\mathsf T})/2$ 的行列式为 $-2$，所以有使欧氏能量瞬时增长的方向。但 $J_*^{\mathsf T}P+PJ_*=\operatorname{diag}(-2,-20)\preceq-2P$，故所有正对角扩散在这个权重下都保持衰减。仅仅证明反应矩阵的谱稳定还不足以得到这种耗散条件。对于第一章会失稳的 $J_0$，在第一个坐标向量上，$J_0^{\mathsf T}P+PJ_0$ 的二次型为 $2P_{11}>0$，由此立刻排除任何这种正对角证书。

## 练习

<div data-mb-exercise="patterns-square-eigenvalue-multiplicity">

**练习 3.1.** 取 $J_0,D_0$ 及边长 $3\pi$ 的正方形。列出全部落在连续失稳区间内的指标对，求其共同的特征值与空间重数。

</div>

<div data-mb-exercise="patterns-equal-area-rectangle-no-growth">

**练习 3.2.** 取 $J_0,D_0$，令 $L_x=12\pi/5$、$L_y=16\pi/15$。核对面积等于边长 $8\pi/5$ 的正方形面积，再比较二者的增长方向数。

</div>

<div data-mb-exercise="patterns-rectangle-growth-and-neutrality">

**练习 3.3.** 取 $J_0,D_0$ 及 $L_x=8\pi/5,L_y=\sqrt2\,\pi$。列出增长模态和非零中性模态，并说明为何其他指标对都不会进入增长区间。

</div>

<div data-mb-exercise="patterns-equal-diffusion-transient-growth">

**练习 3.4.** 取 $J=\left(\begin{smallmatrix}-1&6\\0&-1\end{smallmatrix}\right)$、$D=I$。对 $s=1$、$z(0)=(1,1)^{\mathsf T}$ 求出 $z(t)$，并求 $\tfrac12|z(t)|^2$ 在 $t=0$ 的导数。说明瞬时增大与指数失稳在这个例子里的区别。

</div>

<div data-mb-exercise="patterns-diagonal-metric-condition">

**练习 3.5.** 取 $J=\left(\begin{smallmatrix}-1&4\\0&-2\end{smallmatrix}\right)$ 和 $P=\operatorname{diag}(1,p)$、$p>0$。求使 $J^{\mathsf T}P+PJ$ 严格负定的全部 $p$。选 $p=4$，核对能否在命题 3.1 中取 $\eta=1/4$。

</div>
