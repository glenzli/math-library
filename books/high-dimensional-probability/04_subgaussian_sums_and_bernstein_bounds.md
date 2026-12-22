# 第四章　从次高斯独立和到平方的 Bernstein 界

同一把传感器在固定方向上有小概率给出过大的读数。若把许多条这样的读数平均，误差会不会缩小？若先平方再平均，答案会变，因为平方对罕见的大值更敏感。前三章能用高斯密度直接计算；现在只保留能推动证明的两条信息：指数矩有多大，以及哪些读数相互独立。

## 4.1 线性组合为什么按平方累计尺度

沿用定义 1.2 的矩母函数 $M_Z(t)=\mathbb E e^{tZ}$，$\log$ 表示自然对数。

**定义 4.1（次高斯尺度）。** 若实随机变量 $Z$ 可积且 $\mathbb EZ=0$，并存在一个有限的 $\sigma\ge0$ 使
$$
\mathbb E e^{tZ}\le e^{\sigma^2t^2/2}\qquad(t\in\mathbb R),
\tag{4.1}
$$
则称 $Z$ 是尺度为 $\sigma$ 的次高斯变量。这里的尺度是上界，不预设它等于标准差。条件要求所有正负实参数，而不只要求矩母函数在零附近存在。

**命题 4.2（尾界、二阶矩与独立和）。** 若 $Z$ 满足式（4.1），则 $\mathbb E Z^2\le\sigma^2$。若 $\sigma>0$，对任意 $u>0$，
$$
\Pr(Z\ge u),\ \Pr(Z\le-u)\le e^{-u^2/(2\sigma^2)},\qquad
\Pr(|Z|\ge u)\le 2e^{-u^2/(2\sigma^2)}.
\tag{4.2}
$$
若 $\sigma=0$，则 $Z=0$ 几乎必然。若 $Z_1,\ldots,Z_n$ 相互独立且分别有尺度 $\sigma_i$，则对任意实数 $a_1,\ldots,a_n$，$\sum_i a_i Z_i$ 有尺度 $(\sum_i a_i^2\sigma_i^2)^{1/2}$。

**证明。** 对 $t>0$，指数 Markov 不等式给出 $\Pr(Z\ge u)\le e^{-tu}\mathbb E e^{tZ}\le e^{-tu+\sigma^2t^2/2}$。在 $\sigma>0$ 时取 $t=u/\sigma^2$，得到上尾；把 $Z$ 换成 $-Z$ 得到下尾，二者相加便是绝对值尾界。又由 $\cosh(tZ)\ge1+t^2Z^2/2$，对 $t\ne0$ 有
$$
1+\tfrac12t^2\mathbb E Z^2\le\mathbb E\cosh(tZ)
=\tfrac12\bigl(M_Z(t)+M_Z(-t)\bigr)\le e^{\sigma^2t^2/2}.
$$
这先说明二阶矩有限，再除以 $t^2/2$、令 $t\to0$，得到二阶矩界。若 $\sigma=0$，二阶矩为零。最后，有限个独立变量的指数矩相乘，得到
$$
\mathbb E\exp\!\left(t\sum_i a_iZ_i\right)
=\prod_i M_{Z_i}(ta_i)
\le \exp\!\left(\tfrac12 t^2\sum_i a_i^2\sigma_i^2\right).
$$
所求和已经中心化，因此满足定义 4.1。

## 4.2 只知道读数范围，仍能给出尺度

**引理 4.3（Hoeffding 引理）。** 设 $Y$ 是实随机变量，几乎必然在有限区间 $[a,b]$ 中，其中 $a\le b$。则 $Y-\mathbb EY$ 有次高斯尺度 $(b-a)/2$。

**证明。** 对实数 $t$，令 $\psi(t)=\log\mathbb E e^{t(Y-\mathbb EY)}$。由于 $Y$ 有界，可局部在积分号下对 $t$ 微分两次。用非负函数 $e^{t(Y-\mathbb EY)}/\mathbb E e^{t(Y-\mathbb EY)}$ 重新加权概率，记新方差为 $\operatorname{Var}_t$，求导得 $\psi''(t)=\operatorname{Var}_t(Y)$。新概率仍集中在 $[a,b]$ 内。对中点 $c=(a+b)/2$，有
$$
\operatorname{Var}_t(Y)\le \mathbb E_t (Y-c)^2\le (b-a)^2/4.
$$
其中第一个不等式来自以均值为中心时平方误差最小。$\psi(0)=\psi'(0)=0$，所以对正负 $t$ 都有 $\psi(t)=t^2\int_0^1(1-s)\psi''(st)\,ds\le t^2(b-a)^2/8$。这就是式（4.1）。若 $a=b$，中心化变量恒为零，同一上界仍成立。

**推论 4.4（Hoeffding 不等式）。** 若 $Y_1,\ldots,Y_n$ 相互独立，且 $a_i\le Y_i\le b_i$ 几乎必然，$w_i$ 为确定的实数，令 $D=\sum_i w_i^2(b_i-a_i)^2$。若 $D>0$，则对每个 $u>0$，
$$
\Pr\!\left(\left|\sum_i w_i(Y_i-\mathbb E Y_i)\right|\ge u\right)\le 2e^{-2u^2/D}.
$$
若 $D=0$，加权和几乎必然为零。

**证明。** 引理 4.3 给出各中心化变量的平方尺度 $(b_i-a_i)^2/4$。命题 4.2 将它们合成为 $D/4$，再代入式（4.2）；零尺度由同一命题处理。

**例题 4.5（同样的取值范围，不同的平均波动）。** 独立记录 $1000$ 次试验，每次结果 $Y_i$ 为 $0$ 或 $1$，成功概率可以随试验改变。样本成功比例与其期望相差至少 $0.05$ 的概率有多大？

**解。** 取 $w_i=1/1000$，于是 $D=1/1000$。Hoeffding 界为 $2e^{-5}\approx0.0135$。若只用每次试验的方差不超过 $1/4$，独立性给出比例的方差至多 $1/4000$，Chebyshev 界为 $(1/4000)/0.05^2=0.1$。指数界无需知道哪次试验更容易成功，也不把各次的成功概率误认成同一个参数。

## 4.3 平方以后，指数矩只需在零附近受控

一个标准正态的平方已经说明，不能期待平方仍满足式（4.1）：命题 1.3 显示其矩母函数越过 $t=1/2$ 就发散。此时仍可沿用指数 Markov 法，但在选择参数时必须留在矩母函数有限的区间里。

**定理 4.6（矩条件形式的 Bernstein 不等式）。** 设中心化实随机变量 $W_1,\ldots,W_n$ 相互独立。设有限常数 $b_i\ge0$ 满足
$$
\mathbb E |W_i|^p\le p!\,b_i^p \qquad(p=2,3,\ldots).
$$
令 $b=\max_i b_i$、$V=2\sum_i b_i^2$。若 $b>0$，则对任意 $s>0$，
$$
\Pr\!\left(\left|\sum_i W_i\right|\ge s\right)
\le 2\exp\!\left(-\frac{s^2}{2(V+bs)}\right).
\tag{4.3}
$$
若 $b=0$，这些变量几乎必然全为零。

**证明。** $b=0$ 时直接用二阶矩。以下设 $b>0$。当 $|t|b<1$，矩条件保证 $\sum_{p\ge2}|t|^p\mathbb E|W_i|^p/p!$ 收敛，零阶项和一阶项也绝对可积。因此取期望可以逐项展开指数。因 $\mathbb EW_i=0$，有
$$
\log\mathbb E e^{tW_i}
\le \log\!\left(1+\sum_{p\ge2}(|t|b_i)^p\right)
\le \frac{t^2 b_i^2}{1-|t|b_i}.
$$
指数矩相乘，再以 $b$ 控制分母，得 $\log\mathbb E e^{t\sum_i W_i}\le Vt^2/[2(1-|t|b)]$。对上尾用 $t=s/(V+bs)>0$，因 $V>0$，所用参数严格小于 $1/b$。代入指数 Markov 法，得到
$$
-ts+\frac{Vt^2}{2(1-tb)}=-\frac{s^2}{2(V+bs)} .
$$
下尾用 $-W_i$，矩条件不变，故同界。相加即得式（4.3）。

小的 $s$ 下，分母主要由 $V$ 决定，指数像 $-s^2/(2V)$；当 $bs$ 比 $V$ 大得多时，指数只线性地随 $s$ 下降。这一变化来自可用指数参数的范围，而不是把平方粗略当作了线性误差。

**命题 4.7（次高斯变量的中心化平方）。** 若 $Z$ 有次高斯尺度 $\sigma$，令 $W=Z^2-\mathbb E Z^2$。对每个整数 $p\ge2$，
$$
\mathbb E|Z|^{2p}\le 2(2\sigma^2)^p p!,\qquad
\mathbb E|W|^p\le p!(8\sigma^2)^p.
\tag{4.4}
$$
因此，若 $Z_1,\ldots,Z_n$ 相互独立且都具有一个共同上界尺度 $K>0$，写 $b_*=8K^2$，则对 $u>0$，
$$
\Pr\!\left(\left|\frac1n\sum_i(Z_i^2-\mathbb E Z_i^2)\right|\ge u\right)
\le2\exp\!\left(-\frac{n u^2}{2(2b_*^2+b_*u)}\right).
\tag{4.5}
$$

**证明。** 零尺度时结论直接成立。对 $\sigma>0$，由层积分公式、Tonelli 与式（4.2），
$$
\mathbb E|Z|^{2p}
=\int_0^\infty p v^{p-1}\Pr(Z^2>v)\,dv
\le 2\int_0^\infty p v^{p-1}e^{-v/(2\sigma^2)}\,dv
=2(2\sigma^2)^p p!.
$$
最后一个等号作换元再用分部积分的阶乘递推得到。用 $(a+b)^p\le 2^{p-1}(a^p+b^p)$ 和 Jensen 不等式，有
$$
\mathbb E|Z^2-\mathbb E Z^2|^p
\le 2^{p-1}\!\left[\mathbb E|Z|^{2p}+(\mathbb E Z^2)^p\right]
\le 2^p\mathbb E|Z|^{2p}.
$$
代入第一界并用 $2(4\sigma^2)^p\le (8\sigma^2)^p$ 即得第二界。中心化平方仍相互独立，定理 4.6 以 $s=nu$、$V=2n b_*^2$ 给出式（4.5）。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1**　设 $G$ 为标准正态变量，$\varepsilon$ 是取 $\pm 1$ 各半的独立符号。证明两者都具有次高斯尺度 $1$，且各自的尺度不能取小于 $1$。给出 $2G-\varepsilon$ 的最小次高斯尺度。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2**　设 $Y_1,\ldots,Y_n$ 相互独立，$\mathbb EY_i=m$ 相同，但第 $i$ 个变量的取值区间长度为 $L_i>0$。用 $\sum_i w_iY_i$ 估计 $m$，其中实数权重满足 $\sum_i w_i=1$。求使 Hoeffding 分母 $\sum_i w_i^2 L_i^2$ 最小的权重和最小值；并求 $n=2$、$L_1=1,L_2=2$ 的情形。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3**　设 $X,Y$ 分别有次高斯尺度 $a,b$，可在同一概率空间上任意相关。证明 $XY$ 可积，且 $W=XY-\mathbb E(XY)$ 满足 $\mathbb E|W|^p\le p!(8ab)^p$ 对每个整数 $p\ge2$ 成立。这个结论为什么不需要 $X,Y$ 独立？

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4**　设 $Z_1,\ldots,Z_m$ 都有次高斯尺度 $\sigma$，$m\ge1$，不要求独立。给出 $\max_{j}|Z_j|$ 的尾界，并证明 $\mathbb E\max_j|Z_j|\le \sigma\sqrt{2\log(2m)}$。提示：对 $t>0$，将最大值的指数与各 $e^{tZ_j}+e^{-tZ_j}$ 的和比较。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5**　对独立的标准正态 $G_1,\ldots,G_n$，令 $W_i=G_i^2-1$。证明 $W_i$ 不是次高斯，但在 $|t|\le1/4$ 上有 $\log\mathbb E e^{tW_i}\le 2t^2$。进而给出 $\Pr(|n^{-1}\sum_i W_i|\ge u)$ 的两段上界：$0<u\le1$ 时指数为 $-nu^2/8$，$u\ge1$ 时指数为 $-nu/8$，两段都允许前乘 $2$。

</div>
