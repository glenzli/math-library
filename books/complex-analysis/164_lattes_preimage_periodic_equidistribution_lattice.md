# 第一百六十四章 Lattès 映射的逆像等分布、周期点与格网误差

第163章已经算出由复环面自同源诱导的 Lattès 映射的全部分歧点与周期点数，并构造归一化环面面积的球面推前。现在可以进一步说明：所有高阶逆像（按局部度数计重数）和周期点的等权测度都趋向这个不变概率。证明只需要复平面上的格网求积及双覆盖计数，而且直接给出定量误差。

## 164.1 环面格网的统一求积

设 $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2$，$E=\mathbb C/\Lambda$，记欧氏格胞面积为 $\mathcal A$，$\lambda_E$ 为归一化面积。用商距离

$$
d_E([z],[w])=\inf_{\lambda\in\Lambda}|z-w-\lambda|
$$

度量环面。令 $\mathcal P$ 为 $\Lambda$ 的一个半开基本平行四边形，包含零，记其闭包直径为 $D$。对任一非零格乘子 $a$ 满足 $a\Lambda\subset\Lambda$，它的核 $K_a=a^{-1}\Lambda/\Lambda$ 有 $N_a=|a|^2$ 个元素（第160章）。

格 $a^{-1}\Lambda$ 的基本胞为 $a^{-1}\mathcal P$，直径为 $D/|a|$，面积 $\mathcal A/|a|^2$。取核的每个类的一个代表 $h$，将这些胞平移到 $h+a^{-1}\mathcal P$，再映到 $E$，便覆盖环面且除了边界零面积外两两不交。理由：这些 $h$ 是 $a^{-1}\Lambda$ 模 $\Lambda$ 的陪集代表，整族平移胞在平面上按 $a^{-1}\Lambda$ 铺满，取模 $\Lambda$ 恰合并掉属于同一陪集的胞。再加任意共同平移 $z_0$，仍得一个同样的环面分割。每份胞的归一化面积恰为 $1/N_a$，其任一点到相应网点 $[z_0+h]$ 的商距离至多 $D/|a|$。

对任意连续复函数 $f$ 于环面，定义其连续模

$$
\omega_f(\delta)=\sup\{|f(z)-f(w)|:d_E(z,w)\le\delta\}.
$$

逐胞将积分与网点取值比较，由三角不等式，

$$
\boxed{\left|\frac1{N_a}\sum_{h\in K_a}f(z_0+h)-\int_E f\,d\lambda_E\right|
\le\omega_f(D/|a|).}
$$

这对每个平移 $z_0$ 一致成立。如果 $f$ 是 $L_f$-Lipschitz，右侧至多 $L_fD/|a|$。没有使用格中点独立性或随机抽样；这是完全确定性的网格分割估计。

## 164.2 球面逆像及局部度数计重

沿用第163章：固定自同源 $\varphi_c[z]=[cz]$、$c\Lambda\subset\Lambda$、$N=|c|^2>1$，双覆盖 $\pi=\wp_\Lambda:E\to\mathbb P^1$ 与球面有理映射 $R=R_c$ 满足 $R\pi=\pi\varphi_c$。记 $\mu=\pi_*\lambda_E$。对 $k\ge1$、目标点 $y\in\mathbb P^1$，定义规范化的逆像计重测度

$$
\mu_{k,y}=\frac1{N^k}\sum_{\substack{x\in\mathbb P^1\\R^{\circ k}(x)=y}}
e_{R^{\circ k}}(x)\,\delta_x .
$$

这里 $e_{R^{\circ k}}(x)$ 是局部映射度数，所有这些度数的和为有理映射的次数 $N^k$，故为概率测度。若 $y$ 是分歧值，简单地将不同逆像等权平均未必是同一测度。

取任一 $z\in E$ 使 $\pi(z)=y$。我们证明有精确关系

$$
\int f\,d\mu_{k,y}
=\frac1{N^k}\sum_{\varphi_{c^k}(w)=z}f(\pi w)
$$

对任意连续 $f$ 成立。先设 $z\notin E[2]$，那么 $\pi(z)$ 的逆覆盖为 $z,-z$ 两个不同点。对 $x$ 的球面逆像，取 $w$ 使 $\pi(w)=x$；由半共轭 $c^k w=z$ 或 $-z$ 模格。$w$ 不能是二挠点，因为它的像 $c^kw$ 也将是二挠点，矛盾。所以在一对 $w,-w$ 中恰有一个满足 $c^kw=z$，且由第163章局部度数公式，球面逆像的局部度数均为一。这给出所需一一计数。

若 $z\in E[2]$，则 $\pi^{-1}(y)=\{z\}$。每个球面逆像 $x$ 的所有 $\pi$ 提升都满足 $c^kw=z$。如果 $w\notin E[2]$，它的两张提升 $w,-w$ 都出现在右端，球面局部度数为二（因为 $e_\pi(c^kw)/e_\pi(w)=2$）；若 $w\in E[2]$，只有一张提升且球面局部度数为一。故计重仍完全一致。若选另一提升 $-z$，由 $w\mapsto-w$ 的双射和 $\pi$ 偶性，右端保持不变。

同源逆像集为某一个原像 $z_0$ 加核 $K_{c^k}$。应用第1节网格估计，令 $\tilde f=f\circ\pi$，得到

$$
\boxed{\sup_{y\in\mathbb P^1}\left|\int f\,d\mu_{k,y}-\int f\,d\mu\right|
\le\omega_{\tilde f}(D/|c|^k).}
$$

于是计重逆像测度对所有目标点一致弱收敛到 $\mu$。若球面上的 $f$ 对球面距离 Lipschitz，$\pi$ 是紧环面到球面的光滑映射，其球面度量下微分范数在紧集上有界；由路径长度不等式，$\pi$ 本身为 Lipschitz（常数记为 $C_\pi$）。所以此时右侧至多 $\operatorname{Lip}(f)C_\pi D|c|^{-k}$。这一估计在分歧值也有效，不需要避开它们。

## 164.3 不同周期点的精确加权格和

第163章证明 $R^{\circ k}$ 的不同固定点总数为 $N^k+1$，所有点均排斥。现在令

$$
\nu_k=\frac1{N^k+1}\sum_{R^{\circ k}(x)=x}\delta_x
$$

为这些不同点的等权概率测度（由于乘子不为一，也均为简单的固定点）。对对应环面，令

$$
A_+=\ker(c^k-1),\qquad A_-=\ker(c^k+1),\qquad
N_-^{(k)}=|c^k-1|^2,\quad N_+^{(k)}=|c^k+1|^2.
$$

两组交集为 $I=\{z\in E[2]:c^kz=z\}$，即取负作用在并集上的所有不动点。在上一章的计数基础上，我们现在加入测试函数：$\tilde f(z)=f(\pi z)$ 为偶函数，对于并集中的非固定轨道 $\{z,-z\}$，它恰出现在 $A_+$ 或 $A_-$ 之一，两个点给两份相同值；对于固定于取负的点，恰同时出现在两个核集合中，仍给两份相同值。于是有

$$
\sum_{R^{\circ k}(x)=x}f(x)
=\frac12\left(\sum_{z\in A_+}\tilde f(z)+
\sum_{z\in A_-}\tilde f(z)\right).
$$

因此

$$
\int f\,d\nu_k=
\frac{N_-^{(k)}}{N_-^{(k)}+N_+^{(k)}}
\frac1{N_-^{(k)}}\sum_{A_+}\tilde f
+\frac{N_+^{(k)}}{N_-^{(k)}+N_+^{(k)}}
\frac1{N_+^{(k)}}\sum_{A_-}\tilde f .
$$

这里 $N_-^{(k)}+N_+^{(k)}=2(N^k+1)$，两个系数是非负且和为一。即周期点测度的积分是两族核格网积分的凸组合，不需要从一般周期点等分布理论借结论。

## 164.4 周期点等分布的速率及最小周期限制

注意 $c^k\pm1$ 均为非零自同源乘子，并且

$$
|c^k\pm1|\ge |c|^k-1\longrightarrow\infty .
$$

因此对上一节等式的两个格网分别应用第1节求积，得到

$$
\boxed{
\left|\int f\,d\nu_k-\int f\,d\mu\right|
\le\omega_{\tilde f}\left(\frac{D}{|c|^k-1}\right).
}
$$

若 $f$ 为球面 Lipschitz 函数，速度至多 $\operatorname{Lip}(f)C_\pi D/(|c|^k-1)$，即指数趋零。

这里 $\nu_k$ 包含最小周期整除 $k$ 的点。若只取最小周期恰为 $k$ 的点，结论是否改变？令 $P_k$ 为这些点的集合，$F_k=\operatorname{Fix}(R^{\circ k})$。对 $k\ge2$，若 $x\in F_k\setminus P_k$，其最小周期是 $k$ 的真因子 $j\le\lfloor k/2\rfloor$，故

$$
|F_k\setminus P_k|
\le\sum_{j\mid k,\ j<k}(N^j+1)
\le\sum_{j=1}^{\lfloor k/2\rfloor}(N^j+1)
=O(N^{k/2}).
$$

最后因为 $N\ge2$，几何级数与线性项皆由常数倍 $N^{k/2}$ 控制。于是 $\delta_k=|F_k\setminus P_k|/(N^k+1)=O(N^{-k/2})$。对充分大 $k$，$P_k$ 非空。设 $\nu_k^{\rm prim}$ 为其等权概率；若补集不空，$\nu_k=(1-\delta_k)\nu_k^{\rm prim}+\delta_k\nu_k^{\rm lower}$，其中后者是补集的等权概率，故

$$
\left|\int f\,d\nu_k^{\rm prim}-\int f\,d\nu_k\right|
\le2\|f\|_\infty\delta_k.
$$

补集为空时同一界显然成立。所以最小周期恰为 $k$ 的点仍弱等分布，且附加误差为 $O(\|f\|_\infty N^{-k/2})$。由 $|c|=\sqrt N$，它与 Lipschitz 网格误差处于相同的指数数量级。

## 164.5 从等分布到不变测度的几何意义

既已知 $\mu$ 是环面归一化面积的球面推前，且 $\pi$ 满射，则 $\mu$ 对任意非空球面开集赋正质量：其原像是非空环面开集，具有正面积。与此同时 $\mu$ 没有原子，因为每点在双覆盖下原像有限。上面的等分布因此不仅是周期点的计数结论，还给由格密度与面积推前所决定的明确极限分布。

例如对方格 $\Lambda=\mathbb Z+i\mathbb Z$、乘子 $c=1+i$，有 $N=2$。第 $k$ 次迭代逆像网格的相对尺度为 $2^{-k/2}$，不同周期整除 $k$ 的固定点数为 $2^k+1$。全部固定点及充分大阶数的原始周期点对任意球面 Lipschitz 测试均以 $O(2^{-k/2})$ 误差逼近同一概率 $\mu$。这比单纯说周期点在球面稠密更精确：它给出了固定点在各区域的大样本比例及其对应的测度。

这里并未断言任意有理函数的周期点都能由类似格网描述；本证明使用的是 Lattès 半共轭的额外刚性。下一章将从这些均匀逆像估计推出该测度关于迭代的混合性质和一个唯一性定理。

## 习题

<div data-mb-exercise="ch164-ex01">

证明同源核格网覆盖环面的胞分割及统一求积误差，对 Lipschitz 测试给显式界。

</div>

<div data-mb-exercise="ch164-ex02">

分别处理目标提升为普通点及二挠点，证明球面规范化逆像计重测度的环面核格网表示。

</div>

<div data-mb-exercise="ch164-ex03">

证明周期点测试函数和等于两个乘法核测试和的一半，说明交集二挠点的计数为何恰好正确。

</div>

<div data-mb-exercise="ch164-ex04">

利用格网估计证明逆像与周期点一致或定量等分布结果，再证明只取最小周期 $k$ 点时极限不变并给误差。

</div>

<div data-mb-exercise="ch164-ex05">

对方格乘子 $1+i$ 求具体次数、逆像及周期点的网格误差数量级，并说明为何推前测度具有全支撑且无原子。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十四章)
