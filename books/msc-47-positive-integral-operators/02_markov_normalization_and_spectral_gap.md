# 第二章　抽去总体放大后，剩下的变化为什么会衰减

找到一条能够保持形状的正函数之后，可以用它归一化原积分算子。把任意输入逐点除以这条函数，再扣除每轮共同的放大倍数，原积分算子便成为一条保持常数的平均规则。每个位置在平均时都包含一份共同的权重，所以不同位置的差距逐轮缩小。这个可直接估计的收缩还能给出其余谱点与主特征值的间隔，并说明为何失去严格正性后可能出现周期变化。

## 2.1 用严格正特征函数把积分算子化为概率平均

沿用[第一章](01_positive_kernels_and_ratio_iteration.md)的 $X,\mu,k,T,m,M,\delta,q$。在复 Banach 空间 $E=C(X;\mathbb C)$ 中，以定理 1.2 的严格正连续函数 $\phi$ 作乘法算子 $Ug=\phi g$。因 $\phi\geq m/M>0$，$U$ 有有界逆 $U^{-1}f=f/\phi$。定义

$$
P=\lambda^{-1}U^{-1}TU,\qquad d\nu=\phi\,d\mu .
$$

$\nu$ 是概率测度。利用 $T\phi=\lambda\phi$，有

$$
Pg(x)=\int g(y)\frac{k(x,y)}{T\phi(x)}\,d\nu(y) .
$$

对每个 $x$，这个密度的积分为一，而且 $T\phi(x)\leq M$，故密度至少 $m/M\geq\delta$。因此 $P$ 正、$P1=1$ 且 $\|P\|_{E\to E}=1$。在这里，保持常数且由概率密度平均的算子称为 Markov 算子。

**定理 2.1（上确界范数中的几何收敛）。** 存在唯一的有界线性泛函 $\pi:E\to\mathbb C$ 满足 $\pi(1)=1$ 和 $\pi(Pg)=\pi(g)$。它在实非负函数上取非负值，且对任意 $g\in E$、$n\geq0$，

$$
\|P^n g-\pi(g)1\|_\infty\leq q^n D(g) .
$$

**证明。** 引理 1.1 给出 $D(P^ng)\leq q^n D(g)$，并有 $\|P^{n+1}g-P^ng\|_\infty\leq q^n D(g)$。差的范数可和，所以 $P^ng$ 在 $E$ 中有极限，其直径必为零。以 $\pi(g)$ 表示这个常数。由极限的线性和 $\|P^n\|\leq1$，$\pi$ 是线性有界泛函。常数保持和正性分别给出 $\pi(1)=1$ 与正性，将迭代起点换成 $Pg$ 给出不变性。

为得到所写的常数，令 $h=P^ng$。对任意 $j\geq0$ 和 $x\in X$，因为 $P^j$ 保持常数且是上确界范数收缩，

$$
|P^j h(x)-h(x)|\leq\|P^j(h-h(x)1)\|_\infty\leq D(h).
$$

令 $j\to\infty$ 便得 $\|h-\pi(g)1\|_\infty\leq D(h)\leq q^nD(g)$。若另有有界线性泛函 $\eta$ 满足这两条规范，$\eta(g)=\eta(P^ng)$。取极限并用 $\eta(1)=1$ 得 $\eta(g)=\pi(g)$，故唯一。

## 2.2 几何误差为什么推出整个复谱的间隔

对有界算子，用 $\sigma(T)$ 表示它在 $E$ 上的复谱，由使 $zI-T$ 没有有界逆的复数 $z$ 组成。谱半径定义为谱中各数模的上确界。

**定理 2.2（主特征值代数单性与谱隙）。** $T$ 的谱半径为 $\lambda$。$\lambda$ 的特征空间是 $\mathbb C\phi$，而且对每个 $j\geq1$，$\ker(T-\lambda I)^j=\mathbb C\phi$。其余谱点满足

$$
\sigma(T)\setminus\{\lambda\}\subseteq\{z\in\mathbb C:|z|\leq\lambda q\} .
$$

对任意 $f\in E$，还有算子迭代估计

$$
\|\lambda^{-n}T^nf-\phi\,\pi(f/\phi)\|_\infty
\leq \|\phi\|_\infty q^n D(f/\phi)
\leq 2(M/m)^2q^n\|f\|_\infty .
$$

**证明。** 令 $Y=\ker\pi$。它闭且对 $P$ 不变，并且每个 $g$ 唯一写成 $\pi(g)1+(g-\pi(g)1)$，其中第二项在 $Y$。由定理 2.1 及 $D(g)\leq2\|g\|_\infty$，限制算子 $P_Y=P|_Y$ 满足 $\|P_Y^n\|\leq2q^n$。所以当 $|z|>q$ 时，

$$
\sum_{n=0}^\infty z^{-n-1}P_Y^n
$$

在算子范数中收敛。将部分和与 $zI-P_Y$ 相乘，两侧都得到 $I-z^{-N-1}P_Y^{N+1}$，其中 $N$ 是末项指标。余项趋零，故该和给出 $zI-P_Y$ 的有界双侧逆。常数空间上 $P$ 等于恒等，两个闭子空间的投影有界。因此所有模大于 $q$ 的谱点中只剩下 $1$，而 $1$ 确是特征值。又因 $P_Y-I$ 可逆，其任意正整数次幂也可逆，$\ker(P-I)^j$ 恰为常数空间。由 $zI-T=\lambda U((z/\lambda)I-P)U^{-1}$，可逆性取决于 $(z/\lambda)I-P$。同理由 $(T-\lambda I)^j=\lambda^j U(P-I)^jU^{-1}$，得到各次核。迭代估计直接从定理 2.1 乘回 $\phi$ 得到，再用 $m/M\leq\phi\leq M/m$。

## 2.3 核允许为零时可以保留周期

取离散紧空间 $X=\{1,2\}$ 和两点的均匀概率，令 $k(1,1)=k(2,2)=0$、$k(1,2)=k(2,1)=2$。这时 $T(f(1),f(2))=(f(2),f(1))$。常数向量仍是严格正特征向量，但 $(1,-1)$ 的特征值为 $-1$，绝对值也等于谱半径。它在迭代中逐次换号，所以上节所给的严格谱隙和普遍收敛都依赖正核假设中的统一权重下界。

## 习题

<div data-mb-exercise="positive-integral-02-01">

**2.1** 在均匀两点空间上，取核矩阵 $\begin{pmatrix}3&1\\1&3\end{pmatrix}$。求 $T$ 的两个特征值、归一化的 $\phi$、$P$ 及不变泛函 $\pi$。求 $P^n$ 在 $\ker\pi$ 上的精确范数，并与定理中的 $q$ 比较。

</div>

<div data-mb-exercise="positive-integral-02-02">

**2.2** 对习题 1.2 的可分核 $k(x,y)=a(x)b(y)$，写出 $P$ 和 $\pi$ 的积分公式，说明几轮后 $P^ng$ 就已经等于 $\pi(g)1$。

</div>

<div data-mb-exercise="positive-integral-02-03">

**2.3** 对转置核 $k(y,x)$ 构造归一化的正特征函数 $\psi$。证明它对应的正特征值也是 $\lambda$，并由 $\phi,\psi$ 给出 $\pi(g)$ 的积分公式。

</div>

<div data-mb-exercise="positive-integral-02-04">

**2.4** 取 $X=[0,1]$ 和 Lebesgue 概率。令 $a,b$ 是两个非零非负连续函数，支撑分别包含在 $[0,1/3]$ 和 $[2/3,1]$，并令 $\int a^2=\int b^2=1$。设 $k(x,y)=a(x)a(y)+b(x)b(y)$。求对应 $T$ 的谱和特征值 $1$ 的特征空间，判断它有无严格正的特征函数。

</div>

<div data-mb-exercise="positive-integral-02-05">

**2.5** 对 $f\in E$，证明 $v-Pv=f$ 在 $E$ 中可解当且仅当 $\pi(f)=0$。给出满足 $\pi(v)=0$ 的唯一解和它的上确界范数界。

</div>
