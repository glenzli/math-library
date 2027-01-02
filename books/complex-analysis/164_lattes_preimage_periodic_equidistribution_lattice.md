# 第一百六十四章 Lattès 映射的逆像等分布、周期点与格网误差

第163章确定了复环面自同源诱导的 Lattès 映射的临界点、周期点计数与不变面积测度。本章利用格网求积和二重覆盖的局部计重关系，证明高阶逆像计重测度与周期点等权测度均弱收敛到该不变概率，并给出误差估计。

## 164.1 环面格网的统一求积

设 $\Lambda=\mathbb Z\omega_1+\mathbb Z\omega_2$，$E=\mathbb C/\Lambda$，记欧氏格胞面积为 $\mathcal A$，$\lambda_E$ 为归一化面积。用商距离

$$
d_E([z],[w])=\inf_{\lambda\in\Lambda}|z-w-\lambda|
$$

度量环面。令 $\mathcal P$ 为 $\Lambda$ 的一个半开基本平行四边形，包含零，记其闭包直径为 $D$。对任一非零格乘子 $a$ 满足 $a\Lambda\subset\Lambda$，它的核 $K_a=a^{-1}\Lambda/\Lambda$ 有 $N_a=|a|^2$ 个元素（第160章）。

格 $a^{-1}\Lambda$ 的基本胞为 $a^{-1}\mathcal P$，直径为 $D/|a|$，面积 $\mathcal A/|a|^2$。取核的每个类的一个代表 $h$，将这些胞平移到 $h+a^{-1}\mathcal P$，再映到 $E$，便覆盖环面且除了边界零面积外两两不交。理由：这些 $h$ 是 $a^{-1}\Lambda$ 模 $\Lambda$ 的陪集代表，整族平移胞在平面上按 $a^{-1}\Lambda$ 铺满，取模 $\Lambda$ 恰合并掉属于同一陪集的胞。再加任意共同平移 $z_0$，仍得一个同样的环面分割。每份胞的归一化面积恰为 $1/N_a$，其任一点到相应网点 $[z_0+h]$ 的商距离至多 $D/|a|$。

对环面上的任意连续复值函数 $f$，定义连续模

$$
\omega_f(\delta)=\sup\{|f(z)-f(w)|:d_E(z,w)\le\delta\}.
$$

逐胞将积分与网点取值比较，由三角不等式，

$$
\boxed{\left|\frac1{N_a}\sum_{h\in K_a}f(z_0+h)-\int_E f\,d\lambda_E\right|
\le\omega_f(D/|a|).}
$$

估计对平移参数 $z_0$ 一致成立。若 $f$ 是 $L_f$-Lipschitz 函数，则误差上界为 $L_fD/|a|$。该界由确定性的格胞分割导出。

对连续函数，由环面紧致性知 $\omega_f(\delta)$ 随 $\delta\downarrow0$ 趋于零。格胞直径估计对每个点均适用，包括网点位于半开边界的情形：选择包含零的半开胞，其闭包仍含零，故网点到胞内任一点的距离由闭包直径控制。

## 164.2 球面逆像及局部度数计重

沿用第163章：固定自同源 $\varphi_c[z]=[cz]$、$c\Lambda\subset\Lambda$、$N=|c|^2>1$，双覆盖 $\pi=\wp_\Lambda:E\to\mathbb P^1$ 与球面有理映射 $R=R_c$ 满足 $R\pi=\pi\varphi_c$。记 $\mu=\pi_*\lambda_E$。对 $k\ge1$、目标点 $y\in\mathbb P^1$，定义规范化的逆像计重测度

$$
\mu_{k,y}=\frac1{N^k}\sum_{\substack{x\in\mathbb P^1\\R^{\circ k}(x)=y}}
e_{R^{\circ k}}(x)\,\delta_x .
$$

这里 $e_{R^{\circ k}}(x)$ 为相应的局部映射度数，其总和等于有理映射的次数 $N^k$，故所定义的测度为概率测度。若 $y$ 为分歧值，将不同逆像等权平均所得的测度通常不同于计重测度。

任取 $z\in E$ 满足 $\pi(z)=y$，则有如下积分恒等式：

$$
\int f\,d\mu_{k,y}
=\frac1{N^k}\sum_{\varphi_{c^k}(w)=z}f(\pi w)
$$

该恒等式对任意连续 $f$ 成立。先设 $z\notin E[2]$，此时 $\pi(z)$ 的提升为两个不同的点 $z,-z$。对球面上满足迭代逆像条件的点 $x$，取 $w$ 使 $\pi(w)=x$；由半共轭关系，$c^k w=z$ 或 $-z$ 模格。$w$ 不可能是二挠点，否则其像 $c^kw$ 也是二挠点，与假设矛盾。因此在一对 $w,-w$ 中恰有一个满足 $c^kw=z$。由第163章的局部度数公式，此时球面逆像的局部度数均为一，因而两端逐项对应。

若 $z\in E[2]$，则 $\pi^{-1}(y)=\{z\}$。每个球面逆像 $x$ 的所有 $\pi$ 提升都满足 $c^kw=z$。如果 $w\notin E[2]$，它的两张提升 $w,-w$ 都出现在右端，球面局部度数为二（因为 $e_\pi(c^kw)/e_\pi(w)=2$）；若 $w\in E[2]$，只有一张提升且球面局部度数为一。故计重仍完全一致。若选另一提升 $-z$，由 $w\mapsto-w$ 的双射和 $\pi$ 偶性，右端保持不变。

同源逆像集为任一原像 $z_0$ 与核 $K_{c^k}$ 的陪集。应用第1节的格网求积估计，取 $\tilde f=f\circ\pi$，得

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

由 $N_-^{(k)}+N_+^{(k)}=2(N^k+1)$ 可知两个系数均非负且和为一。因此周期点测度的积分是两族核格网平均的凸组合。

由于固定点集合非空，两个核的基数均为正，且式中的归一化分母恰为它们基数之和。因此即使两个核在二挠点处相交，凸组合仍与不同球面固定点的等权测度完全一致。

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

测度 $\nu_k$ 计入所有最小周期整除 $k$ 的点。下面研究仅对最小周期为 $k$ 的点取平均的情形。记 $P_k$ 为这些点构成的集合，$F_k=\operatorname{Fix}(R^{\circ k})$。对 $k\ge2$，若 $x\in F_k\setminus P_k$，则其最小周期为 $k$ 的真因子 $j\le\lfloor k/2\rfloor$，故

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

也可对每个 $k$ 单独验证最小周期点非空：$k=1$ 时固定点数为 $N+1$；$k\ge2$ 时，令 $m=\lfloor k/2\rfloor\ge1$，则 $\sum_{j=1}^m(N^j+1)\le 2\sum_{j=1}^m N^j$。更精确地，$\sum_{j=1}^m N^j+m\le N^{m+1}-N+m<N^{2m}+1$：当 $m=1$，左侧为 $N+1<N^2+1$；当 $m\ge2$，有 $m\le N^{2m}-N^{m+1}+N$，因为 $N^{2m}-N^{m+1}=N^{m+1}(N^{m-1}-1)\ge N^{m+1}\ge m$。所以低周期点不可能覆盖全部 $N^k+1$ 个固定点。

## 164.5 从等分布到不变测度的几何意义

由 $\mu$ 为环面归一化面积的推前且 $\pi$ 满射可知：任一非空球面开集的原像为非空开集，具有正面积，故 $\mu$ 对该开集赋予正质量。此外，$\mu$ 的每个单点质量均为零，因为二重覆盖下的纤维有限。因此等分布的极限测度具有全支撑且无原子。

例如对方格 $\Lambda=\mathbb Z+i\mathbb Z$、乘子 $c=1+i$，有 $N=2$。第 $k$ 次迭代逆像网格的相对尺度为 $2^{-k/2}$，不同周期整除 $k$ 的固定点数为 $2^k+1$。全部固定点及充分大阶数的原始周期点对任意球面 Lipschitz 测试均以 $O(2^{-k/2})$ 误差逼近同一概率 $\mu$。这比单纯说周期点在球面稠密更精确：它给出了固定点在任意满足 $\mu(\partial B)=0$ 的 Borel 区域 $B$内的大样本比例：由弱收敛，比例趋于该区域的 $\mu$ 质量。对于一般 Borel 集，不能仅凭弱收敛断言这一比例收敛。

上述格网表示依赖于 Lattès 映射的半共轭结构，并不适用于任意有理映射。下一章利用逆像一致估计建立混合性与平衡概率的唯一性定理。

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
