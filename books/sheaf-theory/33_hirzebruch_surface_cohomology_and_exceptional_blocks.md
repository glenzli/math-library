# 第三十三章　在 Hirzebruch 曲面上，哪个系数迫使一条截线留下

同一族射影直线，在底空间换标架时可以带有不同程度的扭转。到 Hirzebruch 曲面上，这份扭转既能从一条负截线的自交读到，也会让一个齐次多项式的不同项对应到底空间上不同次数的线丛。只要有一项的底次数太低，它就没有截面；若靠近负截线所需的项都被排除，这条截线便成了固定分量。最后我们用同一套计数检验四条生成线丛：它们虽始终构成全例外列，却不总是强例外列。

## 33.1　从两条可见截线辨认相对超平面

令 $Y=\mathbf P^1_k$，并取 $\mathcal V=\mathcal O_Y\oplus\mathcal O_Y(e)$，$e\ge0$。按[上一章](32_relative_diagonal_and_rank_two_projective_bundles.md)使用子线约定，令 $X=\mathbf P_Y(\mathcal V)$，$p:X\to Y$。记 $f$ 为纤维除子类，即 $\mathcal O_X(f)=p^*\mathcal O_Y(1)$。令 $\Sigma$ 为子线 $\mathcal O_Y(e)$ 给出的截线。

投影 $\mathcal V\to\mathcal O_Y$ 限制到万有子线，是 $\mathcal O_X(1)$ 的一条截面 $u$，且零点恰是 $\Sigma$。这是重数一：在这根子线旁用“第一坐标除以第二坐标”作仿射法向参量，局部方程就是该参量。故 $\mathcal O_X(\Sigma)=\mathcal O_X(1)$。同理投影到 $\mathcal O_Y(e)$ 是 $\mathcal O_X(1)\otimes p^*\mathcal O_Y(e)$ 的截面 $v$，其零集为另一截线 $\Sigma_\infty$，类为 $\Sigma+ef$。

在任一纤维，一个截点与该纤维横截一次，所以 $\Sigma\cdot f=1$；纤维类彼此等价而可取不相交的代表，得 $f^2=0$。万有子线在 $\Sigma$ 上限制为 $\mathcal O_Y(e)$，于是
$$
\Sigma^2=\deg\mathcal O_X(1)|_\Sigma=-e .
\tag{33.1}
$$
这也与两条截线不相交所得 $\Sigma\cdot(\Sigma+ef)=0$ 相符。

## 33.2　按纤维齐次多项式逐项求上同调

对整数 $a,b$ 写 $\mathcal M_{a,b}=\mathcal O_X(a f+b\Sigma)$。当 $b\ge0$ 时，(32.2) 和投影公式给
$$
p_*\mathcal M_{a,b}
 =\bigoplus_{j=0}^{b}\mathcal O_Y(a-je),\qquad
R^q p_*\mathcal M_{a,b}=0\quad(q>0).
\tag{33.2}
$$
例如第 $j$ 项系数乘 $u^{b-j}v^j$，正给 $\mathcal M_{a,b}$ 的一项；因此 $j$ 计数的是用第二个坐标的次数，不是底丛的次数。利用[第十章的两图计算](10_affines_and_projective_line.md)与 Leray 比较，得到
$$
h^0=\sum_{j=0}^{b}\max(a-je+1,0),\qquad
h^1=\sum_{j=0}^{b}\max(je-a-1,0),\qquad h^2=0 .
\tag{33.3}
$$
若 $b=-1$，则上一章的消失式直接给三组上同调都为零。

对 $b\le-2$，可以用光滑射影曲面的 Serre 对偶（这一标准对偶定理在这里作为输入）。相对余切线丛是 $\mathcal L\otimes\mathcal Q^\vee$，因为一条子线的相对切向量是从该线到商空间的映射。由 (32.1) 和光滑投影的余切短正合列，对行列式取积得到
$$
\omega_X=\mathcal O_X\bigl(-2\Sigma-(e+2)f\bigr).
\tag{33.4}
$$
故令 $a'=-a-e-2$、$b'=-b-2\ge0$，则
$$
h^i(X,\mathcal M_{a,b})=h^{2-i}(X,\mathcal M_{a',b'})
$$
由 (33.3) 全部读出。这里的负次数计算不是把对称幂公式未经检查地延伸到负数。

**命题 33.1（固定负截线）。** 若 $e>0$、$b\ge0$ 且 $a\ge0$，线丛 $\mathcal M_{a,b}$ 的全部截面沿 $\Sigma$ 至少消失
$$
b-\min\bigl(b,\lfloor a/e\rfloor\bigr)
\tag{33.5}
$$
次，而且有截面恰取这个消失阶。对 $b\ge0$，$\mathcal M_{a,b}$ 无底点恰当且仅当 $a\ge be$（也涵盖 $e=0$）。

**证明。** 没有截面的项恰是 $a-je<0$ 的那些，所以允许的最大 $j$ 是 $\min(b,\lfloor a/e\rfloor)$。因 $u$ 在 $\Sigma$ 消失一次、$v$ 在典型截点非零，$u^{b-j}v^j$ 的沿 $\Sigma$ 阶是 $b-j$；乘非零底截面并不改变沿整条 $\Sigma$ 的一般点的阶。于是最小阶就是 (33.5)，取只含最大 $j$ 的一项可达。如果 $a<0$ 则没有非零截面，若 $0\le a<be$，则 $\Sigma$ 已是底点所在的一条固定分量。若 $a\ge be$，在任何给定点，至少一个 $u,v$ 取值非零；取相应的 $u^b$ 或 $v^b$，并选它的底线丛上一只在该底点非零的系数（次数 $a$ 或 $a-be$ 非负），就有在该点取值非零的全局截面。当 $e=0$ 时，$a<0$ 全无截面而 $a\ge0$ 的同一论证仍成立。$\square$

## 33.3　四条线丛何时是强例外的

将 (32.5) 整体张量 $\mathcal O_X(1)$，用[射影直线由两条线丛生成](28_projective_line_diagonal_and_two_line_bundle_resolution.md)的结论得到按顺序排列的四个对象
$$
\mathcal O_X,\quad
\mathcal O_X(f),\quad
\mathcal O_X(\Sigma),\quad
\mathcal O_X(\Sigma+f).
\tag{33.6}
$$
它们生成整个 $D^b_{\mathrm{coh}}(X)$。各对象的自扩张是 $\mathcal O_X$ 的上同调，只有零次的一份 $k$；同一块的逆序态射由底上的 $\mathcal O_Y(-1)$ 的消失给出；跨块逆序则由 $Rp_*\mathcal O_X(-1)=0$ 给出。因此这是一组全例外列。这里“强例外”额外要求任何两项的正次扩张都为零，不只是逆序。

检查前块到后块的正向扩张时，令 $U_\alpha=\mathcal O_X(\alpha f)$、$V_\beta=\mathcal O_X(\Sigma+\beta f)$（$\alpha,\beta\in\{0,1\}$），则
$$
\operatorname{Ext}^i_X(U_\alpha,V_\beta)
=H^i(Y,\mathcal O_Y(\beta-\alpha)\oplus
                 \mathcal O_Y(\beta-\alpha-e)).
\tag{33.7}
$$
若 $e=0$，所有出现的底次数至少为 $-1$，故正次扩张都消失。若 $e\ge1$，取 $\alpha=1,\beta=0$，第二项是 $\mathcal O_Y(-1-e)$，其 $H^1$ 有维数 $e$。所以同一个生成排法在 $e>0$ 并不强例外；完全性与扩张消失是两项不同的性质。

## 习题

[查看本章题解](SOLUTIONS.md#第三十三章)

<div data-mb-exercise="ch33-ex01">

**练习 33.1。** 在 $e=2$ 时算 $\mathcal M_{2,2}$ 的三组上同调维数，给出沿 $\Sigma$ 的最小消失阶，并指出对应底丛的哪一个分量产生了非零高次上同调。

</div>

<div data-mb-exercise="ch33-ex02">

**练习 33.2。** 对 $e=1,b=2$，比较 $a=1$ 与 $a=2$ 的零次截面数及底点。写出用 $u,v$ 拼系数时两个自由系统的区别。

</div>

<div data-mb-exercise="ch33-ex03">

**练习 33.3。** 当 $e=3$，令 $D=2\Sigma+5f$。计算 $D$ 与 $\Sigma,\Sigma_\infty,f$ 的交数。用负交数和 (33.5) 两种理由说明哪条截线成为固定分量，并区分两个理由所给信息的强弱。

</div>

<div data-mb-exercise="ch33-ex04">

**练习 33.4。** 用相对余切线丛与底的典范线丛重新得到 (33.4)，核对 $(K_X+\Sigma)\cdot\Sigma$ 和 $(K_X+f)\cdot f$，再算 $\omega_X$ 的三个上同调维数。

</div>

<div data-mb-exercise="ch33-ex05">

**练习 33.5。** 按 $\alpha,\beta\in\{0,1\}$ 列出四个 $\operatorname{Ext}^1_X(U_\alpha,V_\beta)$ 的维数，并求 $\operatorname{Hom}_X(U_0,V_0)$ 的维数；用它们检查 $e=0,1,2$ 时例外列强不强。

</div>
