# 第二十一章　高斯观测多增加一点强度，究竟多知道了什么

第十九章的 de Bruijn 恒等式把加噪声以后密度微分熵的变化率写成位置 Fisher 信息。现在改从统计估计出发：一个有限取值的随机变量被高斯扰动，观测强度逐渐提高，所得互信息怎样变化？答案能用此时最优平方误差估计的剩余误差表示。这个等式把两个原本按不同方式定义的量联系起来，而且适合从密度与条件期望直接证明。为使微分积分步骤可核查，我们只处理有限支撑的标量真实输入，并明确区分观测输出的微分熵和原变量的离散熵。

## 21.1 后验权重和均方误差

设实随机变量 $X$ 在互异的有限点 $x_1,\ldots,x_d$ 取值，概率 $p_i>0$ 且 $\sum_i p_i=1$。令 $Z\sim N(0,1)$ 独立于 $X$，对 $s\ge0$ 定义观测
$$
Y_s=\sqrt s\,X+Z.
$$
这里 $s$ 是非负观测强度参数，$Z$ 的方差固定为一；若 $X$ 方差为 $v$，实际的中心化信号方差与噪声方差之比为 $sv$。将标准高斯密度记作 $\varphi(y)=(2\pi)^{-1/2}e^{-y^2/2}$，输出密度为
$$
f_s(y)=\sum_{i=1}^d p_i\varphi(y-\sqrt s\,x_i).
\tag{21.1}
$$
Bayes 公式给各点的后验概率
$$
w_i(s,y)=\frac{p_i\exp(\sqrt s\,x_i y-sx_i^2/2)}
{\sum_{j=1}^d p_j\exp(\sqrt s\,x_j y-sx_j^2/2)}.
\tag{21.2}
$$
分母严格为正，且各权重为正、总和一。设 $m_s(y)=\sum_i x_i w_i(s,y)$ 为后验均值，$v_s(y)=\sum_i(x_i-m_s(y))^2 w_i(s,y)$ 为后验方差。

定义最小均方误差
$$
M(s)=\inf_{\widehat x}\mathbb E[(X-\widehat x(Y_s))^2],
\tag{21.3}
$$
下确界在所有平方可积的可测估计函数中取。

**引理 21.1（条件均值与最小误差）。** 有
$$
M(s)=\mathbb E[(X-m_s(Y_s))^2]=\mathbb E[v_s(Y_s)].
\tag{21.4}
$$
并且 $M(s)$ 在 $[0,\infty)$ 上连续，$M(0)=\operatorname{Var}(X)$。

**证明。** 对任意平方可积估计 $\widehat x(Y_s)$ 展开
$$
\mathbb E[(X-\widehat x(Y_s))^2]
=\mathbb E[(X-m_s(Y_s))^2]
+\mathbb E[(m_s(Y_s)-\widehat x(Y_s))^2].
$$
交叉项为零，是因为在给定 $Y_s$ 后，$X-m_s(Y_s)$ 的条件期望为零。所以最小值由后验均值达到，再对平方残差取条件期望得到（21.4）。式（21.2）关于 $s\ge0,y\in\mathbb R$ 连续，若 $|X|\le K$ 则条件方差至多 $K^2$。在同一个 $(X,Z)$ 上构造全部 $Y_s$，随 $s$ 连续；由有界支配收敛，$M(s)$ 连续。当 $s=0$ 时 $Y_0=Z$ 与 $X$ 独立，后验为先验，条件方差等于 $X$ 的原方差。

特别地，若先验为等概率 $-1,1$，则（21.2）给出
$$
m_s(y)=\tanh(\sqrt s\,y),\qquad v_s(y)=1-\tanh^2(\sqrt s\,y).
$$
这是一个具体的非线性估计；它并不等于在原方差与协方差已知条件下拟合的最佳线性函数。

## 21.2 互信息与微分熵之间的关系

用自然对数，以 nat 为单位。记原变量的离散熵为 $H(X)=-\sum_i p_i\log p_i$，条件离散熵为
$$
H(X\mid Y_s)=\int_{\mathbb R} f_s(y)
\left(-\sum_iw_i(s,y)\log w_i(s,y)\right)dy .
$$
它有限且在零与 $\log d$ 之间（当 $d=1$ 时为零）。定义 $I(s)=H(X)-H(X\mid Y_s)$。

后验公式及 $w_i(s,y)/p_i=\varphi(y-\sqrt s\,x_i)/f_s(y)$ 给
$$
I(s)=\sum_i p_i\int_{\mathbb R}\varphi(y-\sqrt s\,x_i)
\log\frac{\varphi(y-\sqrt s\,x_i)}{f_s(y)}\,dy
=h(Y_s)-h(Z).
\tag{21.5}
$$
第一式中的每一项是两个连续密度之间的相对熵；输出微分熵来自合并各分量。有限高斯混合具有第十九章所列的尾部控制，所以这些积分都是有限的。由相对熵非负性知 $I(s)\ge0$。而 $Y_s$ 的方差为 $1+s\operatorname{Var}(X)$，将其密度与同均值同方差的高斯比较，相对熵非负又给出
$$
I(s)\le\frac12\log(1+s\operatorname{Var}(X)).
\tag{21.6}
$$
理由是这个高斯密度的对数为二次式，在两种同均值同方差的分布下积分相同。因此它的熵大于等于原密度的熵，减去标准高斯熵即为上界。特别地，$I(0)=0$，且在零处连续。

## 21.3 I–MMSE 恒等式

对噪声方差参数 $t>0$，定义另一个观测坐标 $U_t=X+\sqrt t\,Z$，密度为
$$
g_t(u)=\sum_i p_i\,\frac1{\sqrt{2\pi t}}\exp(-(u-x_i)^2/(2t)).
$$
当 $t=1/s$ 且 $s>0$，有 $Y_s=\sqrt{s}\,U_{1/s}$。两者的条件信息相同，因为二者互相确定，因而用 $U_{1/s}$ 作条件得到的最小均方误差仍为 $M(s)$。

**引理 21.2（score 与估计误差）。** 对所有 $t>0$，
$$
(\log g_t)'(u)=-\frac{u-\mathbb E[X\mid U_t=u]}{t},
\qquad
J(U_t)=\frac1t-\frac{M(1/t)}{t^2},
\tag{21.7}
$$
其中 $J(U_t)=\int (g_t')^2/g_t$ 为第十九章的标量位置 Fisher 信息。

**证明。** 逐个高斯分量对 $u$ 求导，分量梯度等于原分量乘 $-(u-x_i)/t$。分量加权求和并除以总密度，正是第一式。记 $N_t=U_t-X=\sqrt t Z$，它的条件期望为 $U_t-\mathbb E[X\mid U_t]$，其条件方差与 $X$ 的条件方差相同：给定 $U_t$ 后，只差取负与加上已知常数。因此条件平方分解给
$$
t=\mathbb E N_t^2
=\mathbb E[(U_t-\mathbb E[X\mid U_t])^2]+M(1/t).
$$
将第一式平方并对 $U_t$ 求期望，再代入这条等式即得第二式。

**定理 21.3（信息–MMSE 关系）。** 对有限支撑的 $X$ 和上述高斯观测，
$$
I'(s)=\frac12 M(s)\quad(s>0),\qquad
I(s)=\frac12\int_0^s M(u)\,du .
\tag{21.8}
$$
零点处有右导数 $I'(0+)=\operatorname{Var}(X)/2$。

**证明。** 对 $s>0$ 用密度缩放，$h(Y_s)=h(U_{1/s})+\tfrac12\log s$。第十九章 de Bruijn 恒等式适用于 $U_t$ 的任意局部正时间段：虽然 $X$ 本身离散，但固定 $t_0>0$ 时可在 $U_{t_0}$ 的有限非退化混合上继续加独立高斯噪声，在分布上得到 $U_{t_0+u}$，所以 $d h(U_t)/dt=J(U_t)/2$ 对所有 $t>0$ 成立。局部正时间下的左右微分也可直接由第十九章的高斯尾界获得，不需要对离散 $X$ 写未定义的微分熵。

结合（21.5），链式法则给
$$
I'(s)=\frac1{2s}-\frac1{2s^2}J(U_{1/s})
=\frac1{2s}-\frac{s-s^2 M(s)}{2s^2}
=\frac12 M(s).
$$
第一式证毕。任取 $0<\epsilon<s$ 积分，由引理 21.1 的连续性得到 $I(s)-I(\epsilon)=\tfrac12\int_\epsilon^s M(u)\,du$。由（21.6），$\epsilon\downarrow0$ 时 $I(\epsilon)\to0$；$M$ 在零点连续且有限，故积分收敛到（21.8）第二式。后者在零点求右导数即为所称结果。

这条等式从 score 计算与条件平方分解得到。它不要求最小均方误差有闭式表达；在许多具体先验下，只要能准确计算后验方差，就能得到信息曲线的导数。Guo、Shamai、Verdú 的 [Mutual Information and Minimum Mean-square Error in Gaussian Channels](https://arxiv.org/abs/cs/0412108) 给出更一般的有限功率输入情形；本章只需要、也只证明有限支撑标量输入的版本。

## 21.4 从零观测到完全区分的积分

**推论 21.4（信息与离散熵的总积分）。** 若 $X$ 有有限支撑，则
$$
\lim_{s\to\infty}I(s)=H(X),\qquad
\int_0^\infty M(s)\,ds=2H(X).
\tag{21.9}
$$

**证明。** $d=1$ 时两边均为零，以下 $d\ge2$。记互异取值点的最小距离为 $\Delta=\min_{i\ne j}|x_i-x_j|>0$。对 $s>0$，可简单地将 $Y_s/\sqrt s$ 归到最近的取值点，得一个估计 $\widehat X$。如果 $|Z|<\sqrt s\,\Delta/2$，最近点必是 $X$。所以误分类概率 $P_e=\Pr(\widehat X\ne X)$ 至多 $\Pr(|Z|\ge\sqrt s\,\Delta/2)$，趋于零。

令二元指示 $E$ 表示误分类事件；给定 $X,Y_s$ 后 $E$ 确定。条件离散熵链式法则给 $H(X\mid Y_s)=H(E\mid Y_s)+H(X\mid E,Y_s)$。第一项至多二元熵 $h_2(P_e)$。在 $E=0$ 时 $X$ 是已知的最近点，条件熵为零；在 $E=1$ 时只剩至多 $d-1$ 个可能点，熵至多 $\log(d-1)$。因此
$$
H(X\mid Y_s)\le h_2(P_e)+P_e\log(d-1)\longrightarrow0 .
$$
由 $I(s)=H(X)-H(X\mid Y_s)$ 得第一个极限。式（21.8）中的非负积分随着上界增加趋于其无穷积分；取极限即得到第二式。

例如等概率正负一的离散熵为 $\log2$，所以后验方差曲线的面积恰好 $2\log2$。这个积分不是初始方差决定的：同方差而取值概率不同的先验可以有不同离散熵。本章的积分把信息总量与各个观测强度下的最优估计误差联系起来。

## 习题

<div data-mb-exercise="ch21-ex01">

等概率取 $-a,a$ 的输入，$a>0$。求其后验均值、后验方差，以及 $I'(0+)$ 和 $\int_0^\infty M(s)\,ds$。

</div>

<div data-mb-exercise="ch21-ex02">

设 $X$ 取值 $0,1$，概率为 $1-p,p$，$0<p<1$。由（21.2）求 $\log(w_1/w_0)$（下标直接指取值），写出后验方差，并算零点信息导数。

</div>

<div data-mb-exercise="ch21-ex03">

令 $X$ 的方差为 $v$。对仿射估计 $\widehat X=\mathbb EX+c(Y_s-\sqrt s\,\mathbb EX)$，求最优 $c$ 及其误差，因而证明 $M(s)\le v/(1+sv)$。再由（21.8）得到（21.6）的一个替代证明。

</div>

<div data-mb-exercise="ch21-ex04">

输入 $X$ 取值 $-1,0,1$，概率为 $1/4,1/2,1/4$。计算 $M(0)$、$\int_0^\infty M(s)\,ds$，并与等概率的 $-1/\sqrt2,1/\sqrt2$ 输入比较这两个量。

</div>

<div data-mb-exercise="ch21-ex05">

最大、最小输入值之差为 $D$，最小非零间距为 $\Delta$。利用证明（21.9）中的最近点估计和平方误差，证明对 $s>0$，$M(s)\le D^2\Pr(|Z|\ge\sqrt s\,\Delta/2)$。这是否说明最近点估计本身就是平方误差最优估计？

</div>
