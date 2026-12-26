# 习题解答

## 第一章　从概率搬运得到转移算子与 Ulam 矩阵

<div data-mb-solution="sol-ulam-01-flip" data-mb-for="ulam-01-flip">

**1.1** 在 $(0,1)$ 上，$T$ 的逆分支为 $\tau(y)=1-y$，斜率为 $-1$。依式 (1.1)，对几乎处处的 $y$，

$$
P(2x)(y)=2(1-y),\qquad P^2(2x)(y)=2\bigl(1-(1-y)\bigr)=2y .
$$

分支是反向的，换元时积分上下端互换，长度伸缩由 $|-1|=1$ 给出。若直接使用带符号斜率作分母，原来非负的密度会被赋予负值，积分也会从 $1$ 变成 $-1$。

</div>

<div data-mb-solution="sol-ulam-01-unequal-bins" data-mb-for="ulam-01-unequal-bins">

**1.2** $T^{-1}(I_0)=[0,1/8)\cup[1/2,5/8)$。与 $I_0$、$I_1$ 相交时各保留其中一个长度为 $1/8$ 的区间。因此两个源箱送入 $I_0$ 的比例分别是 $(1/8)/(1/4)=1/2$ 与 $(1/8)/(3/4)=1/6$，剩下质量进入 $I_1$。故

$$
M=\begin{pmatrix}1/2&1/6\\1/2&5/6\end{pmatrix},\qquad
\pi=\begin{pmatrix}1/4\\3/4\end{pmatrix}.
$$

平稳方程第一行给 $\pi_1=3\pi_0$，概率归一后得到所示解，第二行由列和为一随之成立。初始向量 $(1,0)^{\mathsf T}$ 搬运一次后为 $(1/2,1/2)^{\mathsf T}$。将质量除以对应箱长，得到箱内高度 $2$ 与 $2/3$。

</div>

<div data-mb-solution="sol-ulam-01-sign-cancellation" data-mb-for="ulam-01-sign-cancellation">

**1.3** 令 $f=\mathbf 1_{[0,1/2)}-\mathbf 1_{[1/2,1)}$，则 $\|f\|_1=1$。对几乎处处的 $y$，倍增映射的两个逆像分别在左右半区间，故 $(P f)(y)=\tfrac12(1-1)=0$。两个来路带相反符号，产生严格压缩。对于任意非负 $f\in L^1(X)$，则 $P f\ge0$，所以 $\|P f\|_1=\int_X P f\,d\lambda=\int_X f\,d\lambda=\|f\|_1$。

</div>

<div data-mb-solution="sol-ulam-01-cyclic-matrix" data-mb-for="ulam-01-cyclic-matrix">

**1.4** 每个源箱都把全部质量送进另一个箱。因此

$$
M=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

平稳方程给两个坐标相等，故唯一平稳概率向量为 $(1/2,1/2)^{\mathsf T}$。若从第一个箱出发，则偶数步是 $(1,0)^{\mathsf T}$，奇数步是 $(0,1)^{\mathsf T}$。两子列的值不同，逐步向量不收敛。前 $n$ 个向量中两者出现次数最多相差一，所以平均趋于 $(1/2,1/2)^{\mathsf T}$。

</div>

<div data-mb-solution="sol-ulam-01-dyadic-three-steps" data-mb-for="ulam-01-dyadic-three-steps">

**1.5** 每个箱 $j$ 把质量平分给 $2j\bmod8$ 与 $(2j+1)\bmod8$。第 $1$ 步来自 $j=5$，落入编号 $2,3$，各 $1/2$。第 $2$ 步，$2$ 送入 $4,5$，$3$ 送入 $6,7$，四箱各 $1/4$。第 $3$ 步，$4,5,6,7$ 分别送入 $(0,1),(2,3),(4,5),(6,7)$，八箱各 $1/8$。总质量为一，且每箱长度 $1/8$，对应的密度处处为一，正是命题 1.3 给出的结果。

</div>

## 第二章　网格变细后怎样辨认不变密度

<div data-mb-solution="sol-ulam-02-averaging-lipschitz" data-mb-for="ulam-02-averaging-lipschitz">

**2.1** 在箱 $I$ 中，固定 $x\in I$ 后，$\left|f(x)-|I|^{-1}\int_I f(y)\,d\lambda(y)\right|$ 至多为 $|I|^{-1}\int_I C|x-y|\,d\lambda(y)\le C\delta$。对 $X$ 积分即得整体误差界。若 $f(x)=2x$，箱长 $h=1/N$，在以 $c$ 为中点的箱中平均值为 $2c$，误差积分为

$$
\int_{c-h/2}^{c+h/2}2|x-c|\,dx
=4\int_0^{h/2} t\,dt=\frac{h^2}{2}.
$$

共有 $N$ 个箱，故 $\|Qf-f\|_1=1/(2N)$。

</div>

<div data-mb-solution="sol-ulam-02-no-operator-norm" data-mb-for="ulam-02-no-operator-norm">

**2.2** 恒等映射的 $P$ 为恒等算子，故 $\widetilde F_j=\widetilde Q_j^2=\widetilde Q_j$。令 $u_j$ 在每个箱的左半上为 $1$，在右半上为 $-1$。这样 $|u_j|=1$ 几乎处处，每箱平均为零，所以 $\|u_j\|_1=1$ 且 $\widetilde F_j u_j=0$。于是

$$
\|\widetilde F_j-P\|_{L^1\to L^1}
\ge \|(\widetilde F_j-P)u_j\|_1=1 .
$$

定理里的 $f$ 在换网格时固定，这里的 $u_j$ 则随网格改变，正好见证了算子范数无法趋于零。

</div>

<div data-mb-solution="sol-ulam-02-right-mass-decay" data-mb-for="ulam-02-right-mass-decay">

**2.3** 初始质量向量为 $v=(0,1)^{\mathsf T}$。将定理 2.3 中的矩阵 $M$ 逐次乘上，前三步分别得到

$$
(1,0)^{\mathsf T},\qquad(1/2,1/2)^{\mathsf T},\qquad
(3/4,1/4)^{\mathsf T}.
$$

这里 $v-\pi=(-2/3,2/3)^{\mathsf T}$，经过 $n$ 步乘因子 $(-1/2)^n$。两箱密度差的 $L^1$ 范数等于质量差的 $\ell^1$ 范数，因此第 $n$ 步的误差为 $(4/3)2^{-n}$。

</div>

<div data-mb-solution="sol-ulam-02-four-bin-matrix" data-mb-for="ulam-02-four-bin-matrix">

**2.4** 第 $0$、$2$、$3$ 号箱映到左半区间，故各把其质量平分给第 $0$、$1$ 号箱。第 $1$ 号箱映到右半区间，故平分给第 $2$、$3$ 号箱。按质量列向量的约定，

$$
M_4=\frac12\begin{pmatrix}
1&0&1&1\\
1&0&1&1\\
0&1&0&0\\
0&1&0&0
\end{pmatrix}.
$$

乘给定向量后，前两坐标各为 $\tfrac12(1/3+1/6+1/6)=1/3$，后两坐标各为 $\tfrac12(1/3)=1/6$，所以其平稳。相邻两箱分别汇总得 $2/3$ 与 $1/3$，正是两箱平稳向量。细网格把每个半区间内的常数密度等分成两份同样的质量。

</div>

<div data-mb-solution="sol-ulam-02-rate-from-grid-balance" data-mb-for="ulam-02-rate-from-grid-balance">

**2.5** 设 $m=\lfloor n/2\rfloor+1$，用习题 2.1 得 $\|f-Q_m f\|_1\le C2^{-m}$。$Q_m f$ 为概率密度，经过 $m-1$ 步后进入 $V_1$。任意两份概率密度的 $L^1$ 距离至多为 $2$，故进入 $V_1$ 时相对 $f_\star$ 的距离也至多为 $2$。还剩 $n-(m-1)\ge0$ 步，每步把该距离减半。结合 $P$ 的压缩性，

$$
\|P^n f-f_\star\|_1
\le C2^{-m}+2\,2^{-(n-m+1)}
\le (C+2)\,2^{-\lfloor n/2\rfloor}.
$$

最后一步用到 $m\ge\lfloor n/2\rfloor$ 和 $n-m+1=n-\lfloor n/2\rfloor\ge\lfloor n/2\rfloor$，因此也覆盖 $n=0$。

</div>
