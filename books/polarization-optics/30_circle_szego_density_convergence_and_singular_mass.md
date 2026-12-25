# 第三十章　最大平均对数谱的密度究竟如何收敛，奇异质量又到哪里去了

上一章证明了最大平均对数谱 $f_n$ 的目标值收敛到真实测度 $\nu$ 的绝对连续密度 $w$ 的平均对数。不过目标收敛和谱测度的弱收敛并不自动意味着密度逐点收敛，也不保证总变差趋零。本章在有限 Szegő 平均对数条件下，用一个标量凸损失估计真实密度与最大平均对数密度的比值，得到相对比值的强收敛、密度的依测度收敛，以及含奇异部分时准确的 $L^1$ 极限差额。

## 30.1　有限平均对数给出一个精确的比值损失

继续设 $\nu=w\,dm+\nu_s$ 是圆周概率测度，所有 $T_n$ 都正定。记 $f_n=\delta_n/|p_n|^2$，它连续严格正、积分为一、与 $\nu$ 的前 $n$ 阶矩相同。本章增加条件
$$
 \mathcal S(\nu)=\int\log w\,dm>-\infty.
 \tag{30.1}
$$
因为正部分积分有限，该条件等价于 $\log w\in L^1(m)$（选择 $m$ 几乎处处的版本），特别地 $w>0$ 几乎处处。令
$$
 u_n=\frac w{f_n},\qquad
 L_n=\log\delta_n-\mathcal S(\nu)\ge0 .
 \tag{30.2}
$$
由定理29.3，$L_n\to0$。又由第二十四章的矩匹配，
$$
 \int u_n\,dm=\frac1{\delta_n}\int|p_n|^2w\,dm
 =1-\frac1{\delta_n}\int |p_n|^2\,d\nu_s\le1 .
 \tag{30.3}
$$
因此若想估算 $u_n-1$，不仅知道对数均值趋零，也知道算术均值不超过一。后者来自所用密度确切匹配有限矩，并非任意弱收敛的逼近密度都满足。

定义 $\ell(u)=u-1-\log u$（$u>0$），它非负且仅在 $u=1$ 处为零。由 (30.2)–(30.3) 和 $\int\log f_n\,dm=\log\delta_n$，
$$
 \int\ell(u_n)\,dm
 =L_n-\frac1{\delta_n}\int|p_n|^2d\nu_s .
 \tag{30.4}
$$
特别地
$$
 0\le\int\ell(u_n)\,dm\le L_n,\qquad
 0\le\frac1{\delta_n}\int|p_n|^2d\nu_s\le L_n.
 \tag{30.5}
$$
这条恒等式把同一个有限矩的平均对数差分为两种非负损失：连续部分的密度比值不一致，以及奇异部分被极小多项式赋予的平方范数。两部分都必须趋零，但后一部分的**加权**质量趋零不表示奇异测度本身质量趋零。

## 30.2　一个强制接近一的标量不等式

**引理 30.1（比值损失的平方控制）。** 对任意 $u>0$，
$$
 \ell(u)\ge\frac{(u-1)^2}{2\max(1,u)}.
 \tag{30.6}
$$
若 $u$ 是概率空间上的正可积函数，$\int u\le1$ 且 $\int\ell(u)<\infty$，则
$$
 \int|u-1|\le2\sqrt{\int\ell(u)} .
 \tag{30.7}
$$

**证明。** 当 $u\ge1$ 时，
$$
 \ell(u)=\int_1^u\frac{v-1}{v}dv
       \ge\frac1u\int_1^u(v-1)dv=\frac{(u-1)^2}{2u}.
$$
当 $0<u<1$ 时，$\ell(u)=\int_u^1(1-v)/v\,dv\ge(1-u)^2/2$，即另一支。由 (30.6) 和 Cauchy–Schwarz，
$$
 \begin{aligned}
 \int |u-1|
 &\le\sqrt{\int 2\ell(u)}\sqrt{\int\max(1,u)}\\
 &\le 2\sqrt{\int\ell(u)}
 \end{aligned}
$$
其中 $\int\max(1,u)\le\int(1+u)\le2$。证毕。

立即得到在 (30.1) 下，
$$
 \int\left|\frac{w}{f_n}-1\right|dm\le2\sqrt{L_n}
 \longrightarrow0 .
 \tag{30.8}
$$
这还说明对任意固定 $\varepsilon>0$，$m(|u_n-1|>\varepsilon)\le 2\sqrt{L_n}/\varepsilon\to0$。因此 $u_n\to1$ 既在 $L^1(m)$ 中成立，也在 $m$ 依测度意义下成立。

## 30.3　逼近密度的依测度收敛与准确的 $L^1$ 缺口

**定理 30.2（有限平均对数时密度的收敛）。** 在 (30.1) 下，
$$
 f_n\longrightarrow w\quad\text{依 }m\text{ 测度},
 \qquad
 \lim_{n\to\infty}\int|f_n-w|\,dm=\nu_s(\mathbb T).
 \tag{30.9}
$$
特别地，若且唯若 $\nu$ 无奇异质量，逼近密度才在 $L^1(m)$ 中收敛到 $w$。

**证明。** 首先证明依测度收敛。对任意 $\varepsilon,\eta>0$，因 $w$ 有限且可积，可选 $M>0$ 使 $m(w>M)<\eta$。在集合 $w\le M$ 且 $|u_n-1|\le\min(1/2,\varepsilon/(2M))$ 上，$u_n\ge1/2$，所以
$$
 |f_n-w|=\left|\frac w{u_n}-w\right|
 \le2M|u_n-1|\le\varepsilon.
$$
由 (30.8)，对于固定 $\varepsilon,M$，违反第二个条件的集合测度趋零。因此
$\limsup_n m(|f_n-w|>\varepsilon)\le\eta$，让 $\eta\downarrow0$ 即得依测度收敛。

其次，$0\le h_n=\min(f_n,w)\le w$，且 $h_n\to w$ 依测度成立。这里可以直接推出 $\int h_n\to\int w$：对任意 $K>0$，集合 $w>K$ 上 $\int(w-h_n)\le\int_{\{w>K\}}w$，该上界可随 $K\to\infty$ 变任意小。在 $w\le K$ 上再按 $w-h_n>\varepsilon$ 与否分开，得到
$$
 \int_{\{w\le K\}}(w-h_n)dm
 \le K\,m(w-h_n>\varepsilon)+\varepsilon .
$$
固定 $K,\varepsilon$，第一项随 $n$ 趋零；依次取极限、令 $\varepsilon\downarrow0$ 与 $K\to\infty$，得所需积分收敛。于是
$$
 \int|f_n-w|dm
 =\int f_n\,dm+\int w\,dm-2\int h_n\,dm
 \longrightarrow1-\int w\,dm=\nu_s(\mathbb T).
$$
证毕。

本结论并没有推出整个数列的几乎处处收敛。依测度收敛保证存在几乎处处收敛的子列，但单凭这个条件不能把结论加强为全序列逐点收敛。

若用概率测度的总变差距离
$d_{\mathrm{TV}}(P,Q)=\sup_E|P(E)-Q(E)|=\tfrac12|P-Q|(\mathbb T)$，
则 $\nu-f_n dm=(w-f_n)dm+\nu_s$，两部分互相奇异。因此
$$
 d_{\mathrm{TV}}(f_n\,dm,\nu)
 =\frac12\left(\int|f_n-w|dm+\nu_s(\mathbb T)\right)
 \longrightarrow\nu_s(\mathbb T).
 \tag{30.10}
$$
即使所有矩逐阶匹配，最终的总变差距离仍至少有奇异质量造成的缺口。

## 30.4　均匀部分加一个点质量的可计算例子

取 $\nu=(1-s)m+s\delta_1$，$0<s<1$。其真实密度 $w=1-s$，奇异质量 $s$，满足 (30.1)。矩为 $c_0=1$、$c_k=s$（$k\ne0$）。故 Toeplitz 矩阵
$$
 T_n=(1-s)I_{n+1}+s\mathbf1\mathbf1^*,\qquad n\ge0,
$$
其中 $\mathbf1$ 是全一列向量，特征值为 $1-s$（重数 $n$）和 $1+ns$（重数一），由此
$$
 \det T_n=(1-s)^n(1+ns),\quad
 \delta_n=(1-s)\frac{1+ns}{1+(n-1)s}\quad(n\ge1).
 \tag{30.11}
$$
$\delta_0=1$。于是 $\delta_\infty=1-s$，核对定理29.3。

还可以直接求反转极小多项式：
$$
 p_n(z)=1-\frac{s}{1+(n-1)s}\sum_{j=1}^n z^j .
 \tag{30.12}
$$
确实，以常数项固定为一，将其余系数列向量取为 $a$，最小二次型的法方程为
$[(1-s)I_n+s\mathbf1\mathbf1^*]a=-s\mathbf1$，唯一解是所有系数相同且为 $-s/[1+(n-1)s]$，给 (30.12)。

当固定 $z\ne1$ 且 $|z|=1$ 时，几何和 $\sum_{j=1}^n z^j$ 绝对值不超过 $2/|1-z|$，因此 $p_n(z)\to1$，进而 $f_n(z)\to1-s$。而在 $z=1$，
$$
 p_n(1)=\frac{1-s}{1+(n-1)s},\qquad
 f_n(1)=\frac{(1+ns)(1+(n-1)s)}{1-s}
 \sim\frac{s^2}{1-s}n^2 .
 \tag{30.13}
$$
尽管除一点之外密度逐点趋于 $1-s$，每个 $f_n$ 积分仍严格为一。这表明一部分质量集中在越来越窄的区域。具体地，对于任意包含 $1$ 的开弧 $J$（端点不为 $1$），边界两点均没有 $\nu$ 的原子，由弱收敛得 $\int_J f_n dm\to\nu(J)=(1-s)m(J)+s$。而在全圆上 $\int|f_n-(1-s)|dm\to s$。弱收敛、逐点收敛和 $L^1$ 收敛在这个明确例子里确实不是同一件事。

## 习题

<div data-mb-exercise="ch30-ex01">

**30.1　标量损失不消失的条件。** 设 $u>0$ 且 $|u-1|\ge a$，$0<a<1$。利用引理30.1证明 $\ell(u)\ge a^2/[2(1+a)]$，不直接使用 $\ell$ 的单调性。

</div>

<div data-mb-exercise="ch30-ex02">

**30.2　有限阶比值误差。** 假设 $\mathcal S(\nu)$ 有限且某阶的差额 $L_n=10^{-4}$。给出 (30.8) 的 $L^1(m)$ 比值误差上界，以及 $m(|w/f_n-1|>1/5)$ 的上界。

</div>

<div data-mb-exercise="ch30-ex03">

**30.3　带原子的样本谱。** 在 (30.11)–(30.13) 中取 $s=1/2$，计算 $\delta_n$、$p_n(1)$、$f_n(1)$，并给出密度逼近与谱测度的总变差距离极限。

</div>

<div data-mb-exercise="ch30-ex04">

**30.4　奇异部分的加权损失。** 对 (30.11)–(30.12) 的一般 $0<s<1$，求 $\delta_n^{-1}\int|p_n|^2\,d\nu_s$ 的精确值，并求它与归一化目标差额 $L_n$ 的比值极限。

</div>

<div data-mb-exercise="ch30-ex05">

**30.5　有限平均对数不能删去。** 设一概率测度 $\nu$ 在单位圆上纯奇异且具有无限支持。说明所有 $T_n$ 为正定，$f_n\,dm$ 仍弱收敛到 $\nu$，但总变差距离恒为一。解释为何这不违反定理30.2。

</div>

[查看本章题解](SOLUTIONS.md#第三十章)
