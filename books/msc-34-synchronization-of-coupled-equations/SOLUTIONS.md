# 习题解答

## 第一章　图 Laplace 量与共识速率

<div data-mb-solution="sol-soc-01-three-path" data-mb-for="soc-01-three-path">

**1.1** 矩阵及其三组特征对为

$$
\mathcal L=\begin{pmatrix}
1&-1&0\\ -1&2&-1\\0&-1&1
\end{pmatrix},\qquad
\bigl(0,(1,1,1)^{\mathsf T}\bigr),\
\bigl(1,(1,0,-1)^{\mathsf T}\bigr),\
\bigl(3,(1,-2,1)^{\mathsf T}\bigr).
$$

将三个向量分别乘上矩阵，可直接核对特征值。初值就是特征值为一的向量，故解为 $e^{-\kappa t}(1,0,-1)^{\mathsf T}$。

</div>

<div data-mb-solution="sol-soc-01-complete-graph" data-mb-for="soc-01-complete-graph">

**1.2** 由于 $\sum_{j\ne i}(z_j-z_i)=N(\bar z-z_i)$，式 (1.3) 成为 $z_i'=-\kappa Nw(z_i-\bar z)$。$\bar z$ 恒定，故

$$
z_i(t)=\bar z(0)+e^{-\kappa Nw t}(z_i^0-\bar z(0)).
$$

矩阵 $\mathcal L$ 为 $Nw I-w\mathbf1\mathbf1^{\mathsf T}$。它在常数方向为零，在零均值空间等于 $Nw I$，故 $\lambda_2=Nw$。

</div>

<div data-mb-solution="sol-soc-01-disconnected" data-mb-for="soc-01-disconnected">

**1.3** 节点 $3$ 没有邻边，故 $z_3(t)=-1$。第一个分支两节点的平均为 $2$，差初值为 $2$，差方程为 $(z_1-z_2)'=-2\kappa(z_1-z_2)$。所以

$$
z_1(t)=2+e^{-2\kappa t},\qquad z_2(t)=2-e^{-2\kappa t}.
$$

极限为 $(2,2,-1)^{\mathsf T}$。全图平均为一并保持，只有分支内部发生交换，因而每个节点保留自己分支的初始平均。

</div>

<div data-mb-solution="sol-soc-01-adding-edges" data-mb-for="soc-01-adding-edges">

**1.4** 设新权重为 $w'_{ij}\ge w_{ij}$。对每个零均值向量 $z$，式 (1.1) 给 $z^{\mathsf T}\mathcal L'z\ge z^{\mathsf T}\mathcal L z$。在所有零均值单位向量上取最小值，由命题 1.1 的最优性得 $\lambda'_2\ge\lambda_2$。

单位权 $K_3$ 的谱隙是 $3$。把边 $(1,2)$ 加重时，向量 $z=(1,1,-2)^{\mathsf T}$ 在该边的差为零。因此增加的图矩阵对这个向量作用为零，仍有 $\mathcal L'z=3z$。它非零且零均值，故 $\lambda'_2\le3$，和前一不等式合并得 $\lambda'_2=3$。

</div>

<div data-mb-solution="sol-soc-01-pairwise-decay" data-mb-for="soc-01-pairwise-decay">

**1.5** 写 $r_i(t)=z_i(t)-\bar z(0)$。按均方估计，

$$
|z_i(t)-z_j(t)|^2=|r_i(t)-r_j(t)|^2
\le2(|r_i(t)|^2+|r_j(t)|^2)
\le2\sum_k|r_k(t)|^2.
$$

于是由定理 1.2，任意一对的距离至多为 $\sqrt2e^{-\kappa\lambda_2t}(\sum_k|r_k(0)|^2)^{1/2}$。两节点时 $r_2=-r_1$，上面的两个不等式都取等，在线性方程的分歧模式上 (1.4) 也取等，所以 $\sqrt2$ 的因子精确。

</div>

## 第二章　非线性节点和齐频相位的同步

<div data-mb-solution="sol-soc-02-two-linear-nodes" data-mb-for="soc-02-two-linear-nodes">

**2.1** 相加给 $\bar z'=a\bar z$，相减给 $(z_1-z_2)'=(a-2\kappa w)(z_1-z_2)$。所以

$$
\bar z(t)=e^{at}\bar z(0),\qquad
z_1(t)-z_2(t)=e^{(a-2\kappa w)t}(z_1(0)-z_2(0)).
$$

若 $0<a<2\kappa w$ 且 $\bar z(0)\ne0$，平均的绝对值趋于无穷，而节点差趋于零。临界 $a=2\kappa w$ 时，任何非零初始差保持不变，节点不会同步。

</div>

<div data-mb-solution="sol-soc-02-nonlinear-nonexpansion" data-mb-for="soc-02-nonlinear-nonexpansion">

**2.2** 因 $f'(x)=-1+\operatorname{sech}^2x=-\tanh^2x$，有 $-1\le f'(x)\le0$。平均值定理给全局 Lipschitz 常数一，且

$$
(x-y)(f(x)-f(y))=f'(\xi)(x-y)^2\le0
$$

对某个在 $x,y$ 之间的 $\xi$ 成立，故可取 $\ell=0$。对任意连通图，定理 2.1 给出分歧范数至少以指数 $\kappa\lambda_2$ 衰减。换成任意一对节点的距离时再乘第一章给出的 $\sqrt2$ 因子。

</div>

<div data-mb-solution="sol-soc-02-phase-two-node-exact" data-mb-for="soc-02-phase-two-node-exact">

**2.3** 取 $\eta=\theta_1-\theta_2$。两节点的共同频率消去，两个正弦项相减给 $\eta'=-2\kappa w\sin\eta$。初始弧长小于 $\pi$，由定理 2.2，差的所选实值始终在 $(-\pi,\pi)$ 中，因此 $p=\tan(\eta/2)$ 始终有限。利用 $\sin\eta=2p/(1+p^2)$ 得

$$
p'=\tfrac12(1+p^2)\eta'=-2\kappa w p .
$$

所以

$$
\eta(t)=2\arctan\left(e^{-2\kappa wt}\tan\frac{\eta(0)}2\right),
$$

其中反正切取值于 $(-\pi/2,\pi/2)$，恢复出选定的差值分支。

</div>

<div data-mb-solution="sol-soc-02-symmetric-three-phases" data-mb-for="soc-02-symmetric-three-phases">

**2.4** 在旋转坐标中，把 $(-a,0,a)$ 代入右端。中间节点与另外两个节点的正弦作用相反，故导数为零。两端的导数互相相反，正端 $a$ 的导数为

$$
a'=-\kappa w(\sin a+\sin(2a)).
$$

以 $a_0$ 解这个标量方程，再组装 $(-a(t),0,a(t))$ 即得到三节点解，故由唯一性保持此形状。在 $0<a\le a_0<\pi/2$ 内，两正弦和为正，所以 $a$ 非增。零是平衡值，唯一性保证不会跨到负值。若非增函数 $a(t)$ 的极限为正，上式右端在其极限附近被一个严格负的常数控制，矛盾。因此 $a(t)\to0$。

</div>

<div data-mb-solution="sol-soc-02-arc-and-connectivity" data-mb-for="soc-02-arc-and-connectivity">

**2.5** 取两个彼此不连接的两节点分支，给第一分支的两个节点同一旋转坐标 $0$，给第二分支同一坐标 $\pi/3$。各分支内部的相位差为零，且分支间没有作用，所以分歧 $\pi/3$ 始终保留，初始弧长仍小于 $\pi$。另一例取一条正权边上的两个节点，相位为 $0,\pi$。旋转坐标中的相互作用是 $\sin(\pi)$ 与 $\sin(-\pi)$，二者都为零，所以反相状态的分歧保持。后一例的图连通，最短初始弧长恰为 $\pi$。

</div>
