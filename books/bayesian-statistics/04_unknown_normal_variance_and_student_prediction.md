# 第四章　方差未知时的正态更新与 Student 预测

两组读数分别是 $(8,12)$ 和 $(10,10)$，平均值都是 $10$。如果仪器的方差已知，上一章说两组记录给均值的后验相同。但如果连仪器有多稳定都不知道，第二组看起来更加一致，扔掉两组在散布上的差异就不合理。

方差首先改变读数的条件分布，也改变我们对均值的把握。本章先从第二章的 Gamma 积分出发，选择能同时更新这两项的先验。然后把未知方差真正积掉，看看为什么未来读数不再是简单地把一个方差估计值代入正态分布。

## 4.1 方差放在分母，先看它的倒数

**定义 4.1（逆 Gamma 分布）。** 设 $\alpha,\beta>0$。若 $1/V$ 按第二章的形状、率约定服从 $\operatorname{Gamma}(\alpha,\beta)$，则记 $V\sim\operatorname{InvGamma}(\alpha,\beta)$。以 $\lambda=1/v$ 换元，Jacobian 的绝对值为 $v^{-2}$，得到 $V$ 在 $(0,\infty)$ 上的密度
$$
g(v;\alpha,\beta)=\frac{\beta^\alpha}{\Gamma(\alpha)}
v^{-\alpha-1}e^{-\beta/v}.
\tag{4.1}
$$
特别注意 $\beta$ 是 $1/V$ 的 Gamma 率参数；它不是 $V$ 的均值。直接换元或应用引理 2.2，对 $r\ge0$ 有
$$
\mathbb E[V^r]=
\begin{cases}
\displaystyle \beta^r\frac{\Gamma(\alpha-r)}{\Gamma(\alpha)},&r<\alpha,\\
+\infty,&r\ge\alpha.
\end{cases}
\tag{4.2}
$$
实际上，$v^r$ 乘式 (4.1) 后令 $u=\beta/v$，余下积分为 $\int_0^\infty u^{\alpha-r-1}e^{-u}\,du$；当 $\alpha-r\le0$ 时在 $0$ 处发散。故只有 $\alpha>1$ 时，$V$ 的均值才是有限的 $\beta/(\alpha-1)$。

**定义 4.2（正态–逆 Gamma 先验）。** 记 $M$ 为总体均值，$V$ 为单次读数的方差。取 $m_0\in\mathbb R$、$\kappa_0,\alpha_0,\beta_0>0$，先让 $V\sim\operatorname{InvGamma}(\alpha_0,\beta_0)$，再在给定 $V=v$ 时令 $M\sim\mathcal N(m_0,v/\kappa_0)$。本章把这样得到的联合分布记为 $\operatorname{NIG}(m_0,\kappa_0,\alpha_0,\beta_0)$。条件方差会随 $v$ 改变，所以 $M$ 与 $V$ 并不独立：给定较大的 $v$ 时，$M$ 的条件先验也更分散。这是本章所选的先验，不是未知方差时的必然要求。$\kappa_0$ 是固定的相对权重，不是一次读数的精度；给定 $v$ 时均值的先验精度是 $\kappa_0/v$。

## 4.2 样本平均与组内散布各管什么

**命题 4.3（共轭更新及边际密度）。** 设 $(M,V)$ 有定义 4.2 的先验。给定 $(M,V)=(t,v)$ 时，$X_1,\ldots,X_n$ 独立且都为 $\mathcal N(t,v)$。对 $n\ge1$，记 $\overline x=n^{-1}\sum_i x_i$、$S_x=\sum_i(x_i-\overline x)^2$。给定 $X=x$，$(M,V)$ 的后验为 $\operatorname{NIG}(m_{\mathrm p},\kappa_{\mathrm p},\alpha_{\mathrm p},\beta_{\mathrm p})$，其中
$$
\begin{aligned}
\kappa_{\mathrm p}&=\kappa_0+n,&
m_{\mathrm p}&=\frac{\kappa_0m_0+n\overline x}{\kappa_0+n},\\
\alpha_{\mathrm p}&=\alpha_0+\frac n2,&
\beta_{\mathrm p}&=\beta_0+\frac12
\left(S_x+\frac{\kappa_0n}{\kappa_0+n}(\overline x-m_0)^2\right).
\end{aligned}
\tag{4.3}
$$
读数向量的边际密度为
$$
d(x)=(2\pi)^{-n/2}\sqrt{\frac{\kappa_0}{\kappa_{\mathrm p}}}\,
\frac{\Gamma(\alpha_{\mathrm p})}{\Gamma(\alpha_0)}
\frac{\beta_0^{\alpha_0}}{\beta_{\mathrm p}^{\alpha_{\mathrm p}}}.
\tag{4.4}
$$
空记录时无需定义 $\overline x$，后验等于先验，边际质量为一。

**证明。** 先把似然中关于均值的平方拆成组内散布与均值差：
$$
\sum_i(x_i-t)^2=S_x+n(t-\overline x)^2.
$$
再用平方配方，
$$
n(t-\overline x)^2+\kappa_0(t-m_0)^2
=\kappa_{\mathrm p}(t-m_{\mathrm p})^2
 +\frac{\kappa_0 n}{\kappa_{\mathrm p}}(\overline x-m_0)^2 .
\tag{4.5}
$$
所以先验与似然的乘积为
$$
(2\pi)^{-(n+1)/2}
\frac{\sqrt{\kappa_0}\,\beta_0^{\alpha_0}}{\Gamma(\alpha_0)}
\ v^{-\alpha_{\mathrm p}-3/2}
\exp\!\left[-\frac{\beta_{\mathrm p}+\kappa_{\mathrm p}(t-m_{\mathrm p})^2/2}{v}\right].
$$
由式 (4.3)，$\kappa_{\mathrm p},\alpha_{\mathrm p},\beta_{\mathrm p}$ 都严格为正。新的 $\operatorname{NIG}$ 联合密度有同一幂和指数，只需将前面的系数换成 $(2\pi)^{-1/2}\sqrt{\kappa_{\mathrm p}}\,\beta_{\mathrm p}^{\alpha_{\mathrm p}}/\Gamma(\alpha_{\mathrm p})$。因新密度积分为一，两系数之比就是式 (4.4)，它有限且为正。把命题 1.3 的 Tonelli 论证应用于参数对 $(M,V)$ 和读数向量，除以该边际密度便得到后验。

已知 $v$ 时，组内散布 $S_x$ 不影响关于 $t$ 的归一化；未知 $v$ 时，它仍在指数 $e^{-S_x/(2v)}$ 里，不能消掉。式 (4.3) 还显示，如果样本均值与先验中心差得远，联合模型也可能把一部分差异归给较大的方差，而不是把这份差异全部判给均值。

## 4.3 混合之后，正态尾部怎样变厚

**定义 4.4（Student 分布的尺度）。** 对 $\nu>0$、位置 $m\in\mathbb R$ 与尺度平方 $\xi^2>0$，本章用 $\operatorname{Student}_\nu(m,\xi^2)$ 表示密度
$$
f(z)=\frac{\Gamma((\nu+1)/2)}{\Gamma(\nu/2)\sqrt{\pi\nu\xi^2}}
\left(1+\frac{(z-m)^2}{\nu\xi^2}\right)^{-(\nu+1)/2}.
\tag{4.6}
$$
$\nu$ 是自由度，可以不是整数；$\xi^2$ 不是方差。下面直接从正态混合验证式 (4.6) 归一化，并给出真正的方差。

**引理 4.5（正态–逆 Gamma 混合）。** 假设 $V\sim\operatorname{InvGamma}(\alpha,\beta)$、$\alpha,\beta>0$，给定 $V=v$ 时 $Z\sim\mathcal N(m,cv)$、$c>0$。则
$$
Z\sim\operatorname{Student}_{2\alpha}(m,c\beta/\alpha).
\tag{4.7}
$$
其位置 $m$ 是对称中心。只有 $\alpha>1/2$ 时均值才存在且为 $m$；只有 $\alpha>1$ 时二阶中心矩才有限，此时方差为 $c\beta/(\alpha-1)$。

**证明。** 令 $b_z=\beta+(z-m)^2/(2c)>0$。以 $u=b_z/v$ 换元，按引理 2.2，
$$
\begin{aligned}
f_Z(z)
&=\frac{\beta^\alpha}{\Gamma(\alpha)\sqrt{2\pi c}}
  \int_0^\infty v^{-\alpha-3/2}e^{-b_z/v}\,dv\\
&=\frac{\Gamma(\alpha+1/2)}{\Gamma(\alpha)\sqrt{2\pi c\beta}}
   \left(1+\frac{(z-m)^2}{2c\beta}\right)^{-\alpha-1/2}.
\end{aligned}
$$
这就是式 (4.6)，取 $\nu=2\alpha$、$\xi^2=c\beta/\alpha$。Tonelli 定理允许先对 $z$ 积分；每个条件正态密度的积分为一，故混合密度的积分也是一。这也覆盖了定义 4.4 的全部参数：给定 $\nu,m,\xi^2$，可取 $\alpha=\nu/2$、$\beta=\alpha\xi^2$、$c=1$。

对足够大的 $|z-m|$，密度由两个正倍数的 $|z-m|^{-2\alpha-1}$ 分别上下界住。因此绝对中心矩 $\mathbb E[|Z-m|^r]$ 对 $r\ge0$ 有限当且仅当 $r<2\alpha$。若一阶矩有限，对称性给出均值；若不有限，正负两侧各自发散，不能把对称中心当作均值。对二阶中心矩也可直接按方差混合：$\mathbb E[(Z-m)^2]=c\,\mathbb E[V]$，由式 (4.2) 得到所述数值或发散结论。

**推论 4.6（参数后验与读数预测的三个尺度）。** 在命题 4.3 的模型中，给定 $(M,V)$ 时，未来 $h\ge1$ 次读数彼此独立、与旧记录相互独立，且条件分布和过去相同。条件于旧记录，下列三项分别服从 $\operatorname{Student}_{2\alpha_{\mathrm p}}(m_{\mathrm p},c\beta_{\mathrm p}/\alpha_{\mathrm p})$：
$$
\begin{array}{c|c}
\text{待描述的量}&c\\ \hline
M&1/\kappa_{\mathrm p}\\
Y_1&1+1/\kappa_{\mathrm p}\\
\overline Y_h=h^{-1}\sum_{j=1}^hY_j&1/h+1/\kappa_{\mathrm p}.
\end{array}
\tag{4.8}
$$

**证明。** 给定 $V=v$ 和旧数据时，$M\sim\mathcal N(m_{\mathrm p},v/\kappa_{\mathrm p})$。在这个条件下，写 $Y_j=M+E_j$。如命题 3.4 的密度分解，给定 $v$ 和旧记录，各 $E_j\sim\mathcal N(0,v)$ 仍彼此独立且与 $M$ 独立，因它们的条件密度不依赖 $M$。于是三项各是 $\mathcal N(m_{\mathrm p},cv)$，其方差系数依次为表中三项。再按 $V$ 的后验用引理 4.5 积分，得到结论。

未来多测几次会把表中的独立噪声项从 $1$ 降到 $1/h$，但不会重置未知均值或未知方差。同一组未来读数共享这两个参数。练习 4.4 会给出两条预测量，它们相关系数为零，却因共享未知方差而不独立。

**例题 4.7（均值相同，未来区间不同）。** 取先验 $\operatorname{NIG}(10,2,2,3)$。若旧读数为 $(8,12)$，则 $\overline x=10$、$S_x=8$，所以后验参数为 $(10,4,3,7)$。未来单次读数服从 $\operatorname{Student}_{6}(10,35/12)$，其中 $35/12$ 是尺度平方，预测方差为 $(5/4)7/(3-1)=35/8$。若旧读数是 $(10,10)$，只把 $S_x$ 改为 $0$，于是 $\beta_{\mathrm p}=3$，单次预测的尺度平方变成 $5/4$，方差变成 $15/8$。相同的中心和自由度不能说明两份预测同样集中。

这里的共轭还不等于放宽模型假设：给定 $(M,V)$ 后，读数仍须使用同一个稳定的方差和均值，而且条件独立。若这些条件不合仪器，精确积分也只是在精确计算一个不合适的模型。

参数约定可与 Kevin P. Murphy 的 [Conjugate Bayesian Analysis of the Gaussian Distribution，§6](https://groups.seas.harvard.edu/courses/cs281/papers/murphy-2007.pdf) 对照。该文把均值条件方差中的系数写作 $\kappa^{-1}$。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 取先验 $\operatorname{NIG}(0,2,3/2,1)$，给定 $(M,V)$ 后独立观测三条数据 $(-1,2,5)$，每条为 $\mathcal N(M,V)$。求四个后验参数，以及未来单次读数的分布、均值和方差。务必分清尺度平方与方差。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 对同一先验 $\operatorname{NIG}(0,2,1,2)$，比较旧记录 $(0,4)$ 和 $(2,2)$。求两者给出的未来单次预测分布，并求这两个记录的边际密度比（前者除以后者）。解释这个比值为什么不是两个单点概率相除。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 从任意当前 $\operatorname{NIG}(m,\kappa,\alpha,\beta)$ 开始，导出加入一条独立新读数 $z$ 后的参数增量。说明依次处理任何有限组记录与直接用式 (4.3) 批量处理相同；特别从 $\operatorname{NIG}(0,1,1,1)$ 起依次处理 $-1,3$，核对一次批量答案。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 给定旧记录，设 $V\sim\operatorname{InvGamma}(3,2)$ 为方差后验，另有三条给定 $(M,V)$ 时相互独立、都服从 $\mathcal N(M,V)$ 的新读数 $Y_1,Y_2,Y_3$，其给定参数的分布不依赖旧记录。令 $U_1=(Y_1-Y_2)/\sqrt2$，$U_2=(Y_1+Y_2-2Y_3)/\sqrt6$。求两个边际分布，计算 $\operatorname{Cov}(U_1,U_2)$ 和 $\operatorname{Cov}(U_1^2,U_2^2)$。它们为何不独立？

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 对 $n\ge1$ 条独立同方差正态记录，形式上以 $dt\,dv/v$ 作为 $(M,V)$ 的先验测度。它不是概率先验；这里只问似然与该测度的乘积能否归一化。证明它恰在 $n\ge2$ 且 $S_x>0$ 时给出概率后验。若 $x=(0,2)$，求未来单次独立读数的预测分布，并判断预测均值与方差是否存在。

</div>
