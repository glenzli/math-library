# 第八十六章 ADMM 的遍历鞍点差、可行性与目标误差证书

第85章的 ADMM 分裂残差具有最后步的平方根倒数上界。对于实际数值优化，还希望知道如何从迭代的平均值定量保证约束误差和目标误差。本章不要求目标光滑或强凸，而是借助增广乘子更新构造可望远镜求和的鞍点不等式。必须区分分裂目标值与单点可行目标值，两者不能直接等同。

## 86.1 两个次梯度不等式合并

沿用第85章的 $f,g,\rho,r^{k+1},s^{k+1}$，以及鞍点 $x_*,y_*$、最优值 $P_*$。固定任意比较乘子 $v\in\mathbb R^d$。由第85章的近端次梯度证书，

$$
\begin{aligned}
f(x^{k+1})-f(x_*)&\le\langle-y^{k+1}-s^{k+1},x^{k+1}-x_*\rangle,\\
g(z^{k+1})-g(x_*)&\le\langle y^{k+1},z^{k+1}-x_*\rangle.
\end{aligned}
$$

相加及补上 $\langle v,r^{k+1}\rangle$，记 $x=x^{k+1}$、$z=z^{k+1}$、$y=y^{k+1}$、$r=r^{k+1}$、$s=s^{k+1}$，得到

$$
f(x)+g(z)-P_*+\langle v,r\rangle
\le\langle v-y,r\rangle-\langle s,z-x_*\rangle-\langle s,r\rangle.
$$

对 $k\ge1$，$y^k\in\partial g(z^k)$，所以 $\langle s,r\rangle\ge0$。两个剩余内积利用 $y-y^k=\rho r$、$s=\rho(z-z^k)$ 可完全写成平方距离差：

$$
\begin{aligned}
\langle v-y,r\rangle
&=\tfrac1{2\rho}(\|y^k-v\|^2-\|y-v\|^2-\|y-y^k\|^2),\\
-\langle s,z-x_*\rangle
&=\tfrac\rho2(\|z^k-x_*\|^2-\|z-x_*\|^2-\|z-z^k\|^2).
\end{aligned}
$$

这些恒等式对任意比较乘子成立；无需选它为真实最优乘子。

## 86.2 势能及平均鞍点差界

定义 $E_k(v)=\|y^k-v\|^2/(2\rho)+\rho\|z^k-x_*\|^2/2$。由上节，

$$
f(x^{k+1})+g(z^{k+1})-P_*+\langle v,r^{k+1}\rangle
\le E_k(v)-E_{k+1}(v)
-\tfrac1{2\rho}\|y^{k+1}-y^k\|^2
-\tfrac\rho2\|z^{k+1}-z^k\|^2 .
$$

在 $k=1,\ldots,N$ 求和，去掉非正项。记

$$
\bar x_N=\frac1N\sum_{k=1}^N x^{k+1},\qquad
\bar z_N=\frac1N\sum_{k=1}^N z^{k+1}.
$$

凸性和线性约束意味着

$$
f(\bar x_N)+g(\bar z_N)-P_*+
\langle v,\bar x_N-\bar z_N\rangle
\le\frac{E_1(v)}N.
$$

此为关于固定的原最优点和任意比较乘子的有限迭代鞍点差上界。若初值已经满足 $y^0\in\partial g(z^0)$，也可从零开始并将平均和初始势能相应改下标。若没有该条件，直接从零累加时不得删除第一步的交叉残差项。

## 86.3 可行误差和分裂目标误差的显式界

对任意 $v$，第86.2节的右端可计算（若知道 $x_*$ 或对距离有界）。在 $v=y_*$ 时，由鞍点支持不等式，左端非负。令 $\bar r_N=\bar x_N-\bar z_N$ 和 $D_N=f(\bar x_N)+g(\bar z_N)-P_*$，则

$$
D_N\ge-\langle y_*,\bar r_N\rangle\ge-\|y_*\|\|\bar r_N\|.
$$

固定 $R>\|y_*\|$。若 $\bar r_N\ne0$，取 $v=R\bar r_N/\|\bar r_N\|$；若为零，以下可行性上界显然成立。第86.2节给

$$
D_N+R\|\bar r_N\|\le C_R/N,\quad
C_R=\frac{(\|y^1\|+R)^2}{2\rho}+\frac\rho2\|z^1-x_*\|^2.
$$

所以

$$
\|\bar r_N\|\le\frac{C_R}{N(R-\|y_*\|)},\quad
-\frac{\|y_*\|C_R}{N(R-\|y_*\|)}
\le D_N\le C_R/N.
$$

严格大于的半径条件对由此方式得到正的分母是必要的。另一条更直接的可行性证书来自望远镜乘子更新：

$$
\bar r_N=\frac{y^{N+1}-y^1}{N\rho}.
$$

它无需知道 $y_*$ 就可精确计算平均一致性误差，但若要事先给出常数界，则仍需对乘子序列的有界性使用第85章收敛结论或已知距离上界。

## 86.4 可行目标点及有限步证书的局限

$\bar x_N$、$\bar z_N$ 分别落在 $f,g$ 的有效定义域；它们可能不在另一函数的定义域内。因此分裂目标 $f(\bar x_N)+g(\bar z_N)$ 并不是 $\min_u(f(u)+g(u))$ 的任意可行目标值，甚至可能低于最优值。若进一步假设 $g$ 在整个空间为 $L_g$-Lipschitz，则 $\bar x_N$ 可用作共同变量，且

$$
0\le f(\bar x_N)+g(\bar x_N)-P_*
\le C_R/N+L_g\frac{C_R}{N(R-\|y_*\|)}.
$$

这是额外正则性下的真实目标上界；可用角色互换的 Lipschitz 假设得到 $\bar z_N$ 版本。若还想从实际计算获得不依赖未知 $x_*$ 的证书，可在共轭值可计算且有限时利用任意 $v$ 的下界

$$
P_*\ge -f^*(-v)-g^*(v).
$$

再用任意可行共同点 $u$ 的目标作为上界，差值是可计算的最优性证书。这样的证书用途不同于残差阈值，不能在共轭不可计算或共同点不可行时直接给出。

## 习题

<div data-mb-exercise="ch86-ex01">

验证第86.1节两个平方距离恒等式，并证明若第零步已有 $y^0\in\partial g(z^0)$，则第86.2节势能不等式从 $k=0$ 成立。

</div>
<div data-mb-exercise="ch86-ex02">

假设 $\rho=2$，$y^1=0$，$\|z^1-x_*\|\le3$，$\|y_*\|\le1$。取 $R=2$，给出平均可行性误差及分裂目标误差的具体双边界。

</div>
<div data-mb-exercise="ch86-ex03">

由乘子更新及第85章的 Fejér 距离上界，证明 $\|\bar r_N\|\le2\|w^1-w_*\|/(N\rho)$，其中 $w_*=y_*+\rho x_*$。

</div>
<div data-mb-exercise="ch86-ex04">

构造一维有限凸函数的例子，使某一不满足一致性的分裂点的分裂目标严格低于共同变量最优值，并写出为何这不违背第86.3节下界。

</div>
<div data-mb-exercise="ch86-ex05">

设 $f(x)=(x-c)^2/2$、$g(x)=\lambda |x|$，$\lambda>0$。求共轭 $f^*,g^*$，给出任意可行共同点 $u$ 和满足 $|v|\le\lambda$ 的乘子的可计算目标差上界，并找出使差值等于零的一对。

</div>

[本章习题解答](SOLUTIONS.md#第八十六章)
