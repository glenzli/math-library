# 第八章　比较两条预测规则，有时只需看它们分歧的记录

样本上的冠军不一定是总体中的最优规则，不过总风险的波动有时夸大了两条规则之间的差别。例如二值判别中，两条规则在大多数记录上作同样判断；无论这些记录判对还是判错，其损失在相减时都会消掉。于是，一个平均只差一点的候选规则，损失差本身也可能只在少数位置波动。本章先用这种可检验的方差条件证明有限规则集的快率，再从分类的噪声边界和平方风险的分解中辨认它何时成立。

## 8.1 比较的是超额损失，不是两条总风险的独立差

设观测 $Z_1,\ldots,Z_n$ 独立同分布，写 $P g=\mathbb E g(Z_1)$、$P_ng=n^{-1}\sum_i g(Z_i)$。令 $\mathcal F$ 是含 $m$ 个规则的有限非空集合。各损失 $\ell_f(Z)\in[0,1]$，取总体风险最小的一个 $f^\star\in\mathcal F$。定义
$$
g_f=\ell_f-\ell_{f^\star},\qquad
\Delta_f=P g_f\in[0,1].
$$
$f^\star$ 不必为学习者所知，它用于分析。若 $\hat f$ 在 $\mathcal F$ 中最小化 $P_n\ell_f$，则 $P_n g_{\hat f}\le0$。因此坏的候选 $f$ 被选中，要求一个总体期望明显为正的差值，在样本里却不为正。两条损失来自同一份记录，并不独立；差值 $g_f$ 的方差可以比两条损失各自小得多。

## 8.2 指数矩里保留方差项

**引理 8.1（有界变量的单侧 Bernstein 估计）。** 若 $U_1,\ldots,U_n$ 独立同分布、均值为零，$|U_1|\le b$ 且 $\mathbb E U_1^2=\sigma^2$，则对 $u>0$、$b>0$，
$$
\mathbb P\!\left(n^{-1}\sum_i U_i\ge u\right)
 \le\exp\!\left(-\frac{nu^2}{2(\sigma^2+bu/3)}\right).
\tag{8.1}
$$
若 $\sigma^2=0$，左边本来就是零。

**证明。** 对 $k\ge2$，有 $\mathbb E|U_1|^k\le b^{k-2}\sigma^2$ 且 $k!\ge2\cdot3^{k-2}$。对 $0\le\lambda<3/b$，把指数函数展开为幂级数，并利用均值项为零、$\log(1+x)\le x$，得到
$$
\log\mathbb E e^{\lambda U_1}
 \le \frac{\lambda^2\sigma^2}{2(1-\lambda b/3)} .
$$
有界性保证展开可逐项取期望；第二个不等式所用的级数是以 $\lambda b/3$ 为公比的几何级数。各项独立使对数指数矩相加，所以用 Markov 不等式可将式（8.1）的左边压到
$\exp[-n(\lambda u-\lambda^2\sigma^2/(2(1-\lambda b/3)))]$。当 $\sigma^2>0$ 时，取 $\lambda=u/(\sigma^2+bu/3)$，在允许区间内并给出所示指数。若 $\sigma^2=0$，每项几乎必然为零。

## 8.3 差值越难分辨，方差能否一起变小

**定理 8.2（有限规则集的超额风险快率）。** 假设对某些 $B\ge0$、$0\le\beta\le1$，所有 $f\in\mathcal F$ 满足
$$
\operatorname{Var}(g_f(Z_1))\le B\,\Delta_f^\beta ,
\tag{8.2}
$$
其中 $\beta=0$ 时右边按常数 $B$ 理解。则任意 $r>0$ 有
$$
\mathbb P(\Delta_{\hat f}\ge r)
 \le m\exp\!\left(-\frac{n r^{2-\beta}}{2(B+2/3)}\right);
\qquad
\Delta_{\hat f}\le
 \left(\frac{2(B+2/3)\log(m/\delta)}n\right)^{1/(2-\beta)}
\tag{8.3}
$$
中第二式以至少 $1-\delta$ 的概率成立，$0<\delta<1$。若右界超过 $1$，可直接用 $\Delta_{\hat f}\le1$。

**证明。** 固定一个 $\Delta_f>0$ 的候选，若 $P_n g_f\le0$，则 $P g_f-P_n g_f\ge\Delta_f$。将式（8.1）用于 $U_i=\Delta_f-g_f(Z_i)$，有 $b=2$ 且 $\sigma^2\le B\Delta_f^\beta$，所以概率至多
$$
\exp\!\left(-\frac{n\Delta_f^2}{2(B\Delta_f^\beta+2\Delta_f/3)}\right)
\le\exp\!\left(-\frac{n\Delta_f^{2-\beta}}{2(B+2/3)}\right).
$$
这里 $\Delta_f\le\Delta_f^\beta$ 由于 $0<\Delta_f\le1$。若选出的 $\hat f$ 有 $\Delta_{\hat f}\ge r$，至少一位风险差不小于 $r$ 的候选在经验风险上不输给 $f^\star$。对这些候选用并集界，便得第一式；令右边等于 $\delta$ 得第二式。$\beta=1$ 给 $n^{-1}$ 阶（保留对数项），$\beta=0$ 给 $n^{-1/2}$ 阶。这个变化来自方差与风险差的关系，不是光把样本里的最小损失写成总体最小损失。

## 8.4 可在分类规则的分歧区核对条件

**命题 8.3（二值分类的统一噪声间隔）。** 设 $Y\in\{0,1\}$，记 $\eta(x)=\mathbb P(Y=1\mid X=x)$ 的一个版本。损失为 $\ell_f(x,y)=\mathbf1_{\{f(x)\ne y\}}$，并假设 $\mathcal F$ 包含 Bayes 规则 $f^\star(x)=\mathbf1_{\{\eta(x)\ge1/2\}}$。若 $|2\eta(X)-1|\ge h>0$ 几乎必然，则式（8.2）成立，且可取 $\beta=1$、$B=1/h$。

**证明。** 在规则一致处，差值 $g_f$ 恒为零；不一致时，差值取正负一，平方恒为一。条件于 $X=x$，如果 Bayes 规则判为一而 $f$ 判为零，误判概率之差为 $\eta(x)-(1-\eta(x))$；若 Bayes 规则判为零，则相反。故
$$
\Delta_f=\mathbb E[|2\eta(X)-1|\mathbf1_{\{f(X)\ne f^\star(X)\}}],
\qquad
\mathbb E g_f^2=\mathbb P(f(X)\ne f^\star(X)).
$$
后一项在假设下不超过 $\Delta_f/h$，方差又不超过二阶矩。这也说明没有统一噪声间隔时，不能只凭“总体风险差小”推出两规则很少分歧；它们可能恰好在标签接近公平抛币的区域大量分歧。若候选类不包含 Bayes 规则，单凭噪声间隔也不应把同一等式套到两个非 Bayes 候选之间。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** $X$ 为常量，$Y$ 为 Bernoulli$(1/2+\varepsilon)$，其中 $0<\varepsilon<1/2$；允许两条恒定的零一规则。对非最优规则求 $\Delta_f$ 与 $\operatorname{Var}g_f$。解释 $\varepsilon$ 趋零时为什么没有一个与分布无关的常数 $B$ 能保证式（8.2）中任意固定的 $\beta>0$。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 对 $Y\in[0,1]$ 及取值于 $[0,1]$ 的有限预测类，取平方损失。若 $f^\star(x)=\mathbb E[Y\mid X=x]$ 属于该类，求 $\Delta_f$，证明 $\operatorname{Var}g_f\le4\Delta_f$，写出式（8.3）的一个高概率上界。

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 保留命题 8.3 中包含 Bayes 规则的假设，把统一噪声间隔换成 $\mathbb P(|2\eta(X)-1|\le t)\le C t^\alpha$（$0<t\le1$，$\alpha>0$）。通过在 $t$ 两侧拆分分歧集合，得到式（8.2）中的一个 $\beta,B$，并算出式（8.3）的 $n$ 的幂次。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 若近似经验极小的规则满足 $P_n g_{\hat f}\le a$，其中 $a\ge0$ 确定，证明对任意 $r>0$、$r\ge2a$，
$\mathbb P(\Delta_{\hat f}\ge r)\le m\exp[-n r^{2-\beta}/(8(B+1/3))]$。指出这条界与优化误差 $a$ 如何合并。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 若 $\ell_{f^\star}(Z)=0$ 几乎必然、其他损失也都为零一值，固定一条风险为 $\Delta>0$ 的规则，求它在样本上不输给 $f^\star$ 的精确概率。推广到有限规则集，用并集界给一个风险上界，并说明这里的快率不需先调用 Bernstein 不等式。

</div>
