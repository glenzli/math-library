# 第十四章　哪些权重允许用区间平均控制局部峰值

第八章在实线上用区间平均度量一个信号的局部峰值。若在计算误差时，把不同位置的重要性记成一个权重，小权重处的信号即使很高也不贵；可是在普通区间平均里，它仍然会抬高相邻位置的读数。真正需要限制的是同一个区间里，高权重和低权重能反差多大。本章从一个具体的测试函数倒推出这种限制。

## 14.1 在一个区间里同时看权重与倒数

设 $1<p<\infty$，$p'=p/(p-1)$，权重 $w$ 几乎处处正且有限，并在每个有界区间上可积。记 $w(E)=\int_E w(x)\,dx$、$\sigma=w^{-1/(p-1)}$，用 $\langle g\rangle_I$ 表示 $g$ 在区间 $I$ 上关于长度的平均。定义 Muckenhoupt 特征
$$
[w]_{A_p}
=\sup_I \langle w\rangle_I\langle\sigma\rangle_I^{p-1},
\qquad
\|f\|_{L^p(w)}
=\left(\int_{\mathbb R}|f|^p w\right)^{1/p}.
\tag{14.1}
$$
上确界取遍正长度的有界区间；若有限，称 $w\in A_p$。归一化不是引入一个新的信号平均：原极大算子仍是
$$
Mf(x)=\sup_{I\ni x}\langle |f|\rangle_I .
$$
改变的是衡量输入与输出大小的测度。若 $w\in A_p$，则 $\sigma$ 局部可积，Hölder 不等式也保证每个 $f\in L^p(w)$ 局部可积。特征至少为一：把 $1$ 写成 $w^{1/p}\sigma^{1/p'}$ 后对 $I$ 应用 Hölder，得 $1\le\langle w\rangle_I^{1/p}\langle\sigma\rangle_I^{1/p'}$。

**例题 14.1（平均权重相同，风险可以不同）。** 在等长两半上分别取权重 $\varepsilon$ 与 $2-\varepsilon$，其中 $0<\varepsilon<1$。它与恒等权重有相同的平均值一，但在 $p=2$ 时，区间特征是
$$
\frac12\left(\frac1\varepsilon+\frac1{2-\varepsilon}\right)
=\frac{1}{\varepsilon(2-\varepsilon)}.
$$
把信号放在第一半去做区间平均，第二半依然会收到这份贡献；只检查 $\langle w\rangle_I$ 无法控制这种放大。

## 14.2 从弱型不等式倒推必要条件

**命题 14.2（区间测试）。** 若存在常数 $C$，使每个 $f\in L^p(w)$（只需先要求有界、支集有界者）满足
$$
\sup_{\lambda>0}\lambda\,w(\{Mf>\lambda\})^{1/p}
\le C\|f\|_{L^p(w)},
\tag{14.2}
$$
则 $[w]_{A_p}\le C^p$。若区间限定在一个固定的二进网格，这个结论对相应的二进极大算子和二进特征同样成立。

**证明。** 固定区间 $I$，令 $f_T=\mathbf1_I\min(\sigma,T)$。对 $x\in I$，$Mf_T(x)\ge\langle f_T\rangle_I$（端点不影响测度）。在 (14.2) 中取 $\lambda$ 从下方趋向这个平均值，得到
$$
w(I)\langle f_T\rangle_I^p
\le C^p\int_I f_T^p w
\le C^p\int_I f_T .
$$
最后一步用 $f_T\le\sigma$，因而 $f_T^{p-1}w\le1$。除以正数 $\int_I f_T$，整理为 $\langle w\rangle_I\langle f_T\rangle_I^{p-1}\le C^p$。单调收敛允许 $T$ 走向无穷，既证明 $\sigma$ 在 $I$ 上可积，也得到所需区间特征。若算子只看二进区间，那么只在该网格中的 $I$ 上重复同一个检验即可。这一必要条件与充分条件的原始背景见 [Muckenhoupt 的论文](https://doi.org/10.1090/S0002-9947-1972-0293384-6)。

## 14.3 固定二进网格时，必要条件恰好够用

将网格每层的区间排成实线的分割，相邻两层由把每个大区间对半切开得到。以标准网格为例，区间是 $2^k[j,j+1)$，$j,k\in\mathbb Z$。记 $M_{\mathcal D}$ 为只取这些区间的极大算子，$[w]_{A_p(\mathcal D)}$ 为 (14.1) 只在该网格上取的特征。

**定理 14.3（二进弱型常数）。** 在固定二进网格上，(14.2) 的最小常数（把 $M$ 换为 $M_{\mathcal D}$）恰为 $[w]_{A_p(\mathcal D)}^{1/p}$；特征无穷时不存在有限常数。

**证明。** 下界由命题 14.2 给出。为证上界，设 $K=[w]_{A_p(\mathcal D)}<\infty$，先只看长度介于 $2^{-N}$ 和 $2^N$ 的区间。把平均值超过 $\lambda$ 的区间按包含关系选出极大者。每个超阈值区间都有一个选出的祖先，且网格区间不是相离就是相含，因此这些极大区间两两不交，其并恰是截断算子的超水平集。每个选中 $I$ 满足
$$
\begin{aligned}
\lambda^p w(I)
&\le w(I)\left(\frac{1}{|I|}\int_I |f|w^{1/p}\sigma^{1/p'}\right)^p\\
&\le \frac{w(I)\sigma(I)^{p-1}}{|I|^p}\int_I |f|^p w
\le K\int_I |f|^p w.
\end{aligned}
\tag{14.3}
$$
对不交区间求和后扩大尺度范围；超水平集单调增加到 $\{M_{\mathcal D}f>\lambda\}$。于是弱型常数至多 $K^{1/p}$。下一章将解决直接从这个原指数弱型不等式得不到的强型结论。

## 14.4 幂权给出能过关的精确指数范围

**命题 14.4（实线的幂权）。** 对 $w_\beta(x)=|x|^\beta$（零点的赋值不重要），$w_\beta\in A_p$ 当且仅当 $-1<\beta<p-1$。在这个范围内，
$$
D_{\beta,p}\le[w_\beta]_{A_p}\le C_p D_{\beta,p},
\qquad
D_{\beta,p}=\frac{1}{(\beta+1)(1-\beta/(p-1))^{p-1}},
\tag{14.4}
$$
其中 $C_p$ 可只依赖 $p$，不依赖 $\beta$ 在范围中的位置。

**证明。** 原权和倒数幂在含零的区间上都可积，必须分别满足 $\beta>-1$ 和 $-\beta/(p-1)>-1$。用区间 $(0,r)$ 算两项平均值，幂次 $r^\beta$ 与 $(r^{-\beta/(p-1)})^{p-1}$ 抵消，恰得到 $D_{\beta,p}$，从而得下界。设任意区间 $I$ 长 $L$。若它与零的距离至少为 $L$，其上最大和最小的 $|x|$ 之比至多二，因而特征至多 $\sup_I w_\beta/\inf_I w_\beta\le2^{|\beta|}$。否则 $I\subset[-2L,2L]$，两项平均值各至多是大区间对应平均的四倍。大区间关于零对称，特征等于 $D_{\beta,p}$；两个四倍合计给出 $4^pD_{\beta,p}$。前一情形也可并入该界，因为 $D_{\beta,p}\ge1$ 且 $|\beta|\le\max(1,p-1)$。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 在区间 $I=[0,1)$ 的左、右半取 $w=1,9$，取 $p=2$。算这个区间的局部特征，再用 $f=\sigma\mathbf1_I$ 比较 $I$ 上由平均值给出的输出范数下界和输入范数。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 对 $1<p<q$，证明 $[w]_{A_q}\le[w]_{A_p}$。给定这样的 $p,q$，用幂权举例说明 $A_q$ 不必包含于 $A_p$。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 取 $p=3$，计算 $w(x)=|x|$ 在 $(-r,r)$ 的局部特征。把权重换成 $|x|^2$ 以后，为什么不能通过加大常数恢复 $A_3$？

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 设 $K=[w]_{A_p}<\infty$，$E\subset I$ 可测。证明 $w(E)/w(I)\ge K^{-1}(|E|/|I|)^p$，进而给出 $w(2I)/w(I)$ 的上界，其中 $2I$ 长度是 $I$ 的两倍、中心相同。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 取 $p=2$，令 $w(x)=1$ 当 $x<0$，$w(x)=\sqrt{x}$ 当 $x>0$。说明标准二进网格上它有有限特征，但普通 $A_2$ 特征无穷。指出固定网格遗漏了哪一类区间。

</div>
