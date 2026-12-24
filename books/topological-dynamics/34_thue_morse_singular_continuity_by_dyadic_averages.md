# 第三十四章　相关不趋零的谱，怎样既没有原子又没有密度

Thue–Morse 符号谱的 Fourier 系数在 $1,2,4,8,\ldots$ 上始终是 $-1/3$，所以不能像一般可积密度的 Fourier 系数那样趋零。但这一条稀疏子列也告诉不了我们谱是否由原子组成。要证明谱是奇异连续的，需要两次检验：先看全部 Fourier 系数平方的平均，再找一个函数，使它在倍增映射下的时间平均对两种测度给出不同的答案。

## 34.1 四个一组，平方和就长不快

取[上一章](33_thue_morse_autocorrelations_and_riesz_products.md)构造的 $\mu$，以 $\eta(k)$ 记其 Fourier 系数。定义 $S(N)=\sum_{j=0}^{N-1}|\eta(j)|^2$。令 $a=\eta(k)$、$b=\eta(k+1)$，用两次二进递推得到
$$
\bigl(\eta(4k),\eta(4k+1),\eta(4k+2),\eta(4k+3)\bigr)
=\bigl(a,(b-a)/4,-(a+b)/2,(a-b)/4\bigr).
\tag{34.1}
$$
四项的平方和为 $a^2+(a+b)^2/4+(a-b)^2/8$，至多为 $3a^2/2+b^2/2$，相差恰是 $(a-b)^2/8$。对 $0\le k<N$ 求和，得到
$$
S(4N)\le 2S(N)+\tfrac12\bigl(\eta(N)^2-\eta(0)^2\bigr)\le2S(N).
\tag{34.2}
$$
最后一步用 $|\eta(N)|\le1=\eta(0)$。由 $S(1)=1$，得 $S(4^j)\le2^j$。若 $4^{j-1}\le N<4^j$，用单调性便有 $S(N)/N\le2^j/4^{j-1}\to0$。也就是说，并非每个系数都变小，但平方和的比例变小。

**命题 34.1（无原子）。** $\mu(\{t\})=0$ 对每个 $t\in\mathbb T$ 成立。

**证明。** 对任意圆周概率 $\nu$，交换一次积分和有限求和，得
$$
\frac{1}{2N+1}\sum_{k=-N}^{N}|\widehat\nu(k)|^2
=\iint_{\mathbb T^2}\frac{1}{2N+1}\sum_{k=-N}^{N}e^{2\pi ik(x-y)}\,d\nu(x)d\nu(y).
\tag{34.3}
$$
核的绝对值至多一。对 $x=y$ 它等于一，对 $x\ne y$，几何级数的和有一个只依赖 $x-y$ 的界，除以 $2N+1$ 后趋零。支配收敛给极限为积测度赋给对角线的质量，即所有原子质量的平方和。因此平方平均为零恰当没有原子。对 $\mu$，由 $\eta(-k)=\eta(k)$ 和 (34.2)，平均确实趋于零，结论成立。

## 34.2 用同一个倍增映射区分两种测度

仅从部分 Fourier 系数不衰减，可知 $\mu$ 不是绝对连续测度，但还不能排除它混有一部分密度。要证明**整个**测度与长度测度奇异，我们构造一个长度为零、$\mu$ 质量为一的集合。

令 $f(t)=\cos(2\pi t)$，取 $D(t)=2t\bmod1$。$\mu$ 与长度测度 $\lambda$ 都由 $D$ 保持，$f$ 的均值分别为 $-1/3$ 和 $0$。对任意不小于一的滞后 $r$，和差化积给
$$
\int f(t)f(D^rt)\,d\mu(t)
=\tfrac12\bigl(\eta(2^r-1)+\eta(2^r+1)\bigr).
$$
令 $a=\eta(1)=-1/3$、$b_r^\pm=\eta(2^r\pm1)$。由 (33.2) 和 $\eta(2^r)=a$ 得 $b_r^\pm=-\frac12(a+b_{r-1}^\pm)$，其不动点为 $-a/3=1/9$。初值 $b_0^-=\eta(0)=1$，$b_0^+=\eta(2)=-1/3$，故
$$
C_\mu(r):=\int f(f\circ D^r)\,d\mu-\left(\int f\,d\mu\right)^2
=\tfrac29(-1/2)^r,\qquad r\ge0 .
\tag{34.4}
$$
同一公式在零滞后也对，因为 $\int f^2\,d\mu=(1+\eta(2))/2=1/3$。对 $\lambda$，不同倍增频率的余弦正交，故 $C_\lambda(0)=1/2$，$C_\lambda(r)=0$（$r\ge1$）。

**定理 34.2（奇异连续性）。** $\mu$ 无原子且与圆周长度测度互相奇异。

**证明。** 写 $M_N(t)=N^{-1}\sum_{j=0}^{N-1}f(D^jt)$。对 $\nu=\mu$ 或 $\lambda$，用倍增不变性将方差按滞后分组，有
$$
\operatorname{Var}_\nu(M_N)
=\frac{N C_\nu(0)+2\sum_{r=1}^{N-1}(N-r)C_\nu(r)}{N^2}
\le \frac{|C_\nu(0)|+2\sum_{r\ge1}|C_\nu(r)|}{N}.
$$
右边为 $O(1/N)$。令 $N=j^2$，对固定误差阈值，Chebyshev 不等式给出可求和的偏差概率；用第一 Borel–Cantelli 引理，再对阈值 $1,1/2,1/3,\ldots$ 取交，得到 $M_{j^2}\to\int f\,d\nu$ 在 $\nu$ 下几乎处处成立。也可得到全序列：当 $j^2\le N<(j+1)^2$ 时，$|f|\le1$ 给 $|M_N-M_{j^2}|\le 2(N-j^2)/N\to0$。

因此 Borel 集 $\{t:\lim_N M_N(t)=-1/3\}$ 的 $\mu$ 质量为一，而 $\lambda$ 质量为零，因为在 $\lambda$ 下极限是零。结合命题 34.1，说明符号函数的谱确为奇异连续谱。

## 习题

[查看本章题解](SOLUTIONS.md#第三十四章)

<div data-mb-exercise="ch34-ex01">

**练习 34.1。** 从二进递推重算 (34.1)。证明四项平方和等于 $3a^2/2+b^2/2-(a-b)^2/8$，并解释对 $k$ 求和后为什么末尾只留下 $\eta(N)^2-\eta(0)^2$。

</div>

<div data-mb-exercise="ch34-ex02">

**练习 34.2。** 对概率 $\nu=\tfrac12(\delta_0+\delta_{1/2})$ 计算全部 Fourier 系数与 (34.3) 的极限，再用原子平方和核对。

</div>

<div data-mb-exercise="ch34-ex03">

**练习 34.3。** 求 $\eta(2^r-1)$、$\eta(2^r+1)$ 的各自闭式，并验算 $r=1,2$ 对应的 $C_\mu(r)$。

</div>

<div data-mb-exercise="ch34-ex04">

**练习 34.4。** 计算 $\lim_{N\to\infty}N\operatorname{Var}_\mu(M_N)$ 与 $\lim_{N\to\infty}N\operatorname{Var}_\lambda(M_N)$。前一个计算中不能把协方差全换成绝对值。

</div>

<div data-mb-exercise="ch34-ex05">

**练习 34.5。** 对任意固定整数 $k,\ell$，证明 $\eta(2^rk+\ell)\to\eta(k)\eta(\ell)$。由此证明两个三角多项式 $p,q$ 满足 $\int p(D^rt)q(t)\,d\mu\to\int p\,d\mu\int q\,d\mu$。

</div>
