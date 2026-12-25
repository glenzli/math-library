# 第四十四章　经验分布已经很准，为什么密度端点仍可能跳得很高

把经验分布压成递减密度之后，可以稳定地逼近整条累计曲线，但读密度等于读累计曲线的斜率。累计曲线相差一点点，若只在很短的横坐标距离上比较，斜率误差就会被放大。内点有左右两侧，可以用单调形状约束和一个明确的窗口控制这种放大；在左端点，第一位样本可能意外地贴近零，产生一条极陡的起始线。下面给出能同时对很多点使用的斜率区间，并算出端点的真正反例。

## 44.1 最小凹包络不会放大累计分布的统一误差

沿用[上一章](43_grenander_mle_and_pooled_empirical_slopes.md)的非增密度 $f$，其累计分布 $F$ 在 $[0,1]$ 上凹。记 $\mathbb F_n$ 为经验累计分布，$\widehat F$ 为最小凹上包络。在事件
$$
 \mathcal E_\epsilon=\{\|\mathbb F_n-F\|_\infty\le \epsilon\}
$$
上，$\widehat F\ge\mathbb F_n\ge F-\epsilon$。与此同时，$F+\epsilon$ 是盖住 $\mathbb F_n$ 的一个凹函数，因此 $\widehat F\le F+\epsilon$。由此 $\|\widehat F-F\|_\infty\le\epsilon$；不需要额外付一个拟合误差。所说的最小性对所有凹上界成立，并不要求拿来比较的 $F+\epsilon$ 本身是合法分布函数。

对独立同分布观测，可用[第二十三章](23_empirical_cdf_bands_and_exact_ks.md)的 DKW 不等式作为已知输入：取 $\epsilon=\sqrt{\log(2/\alpha)/(2n)}$，事件 $\mathcal E_\epsilon$ 的概率至少是 $1-\alpha$。以下确定性后果都在同一个事件上成立，所以同时性不会因计算多个位置而失效。

## 44.2 内点有左右割线，可以直接给真斜率上下界

取内点 $x$，以真密度的左连续值 $f(x)$ 为目标，左右区间的长度都取 $h>0$ 且 $[x-h,x+h]\subseteq[0,1]$。由密度不增，
$$
 \frac{F(x+h)-F(x)}{h}\le f(x)
      \le\frac{F(x)-F(x-h)}{h}.
$$
因为每个 CDF 差的两端各可能错 $\epsilon$，在 $\mathcal E_\epsilon$ 上，真密度必在
$$
 \left[
 \max\!\left(0,\frac{\mathbb F_n(x+h)-\mathbb F_n(x)-2\epsilon}{h}\right),
 \frac{\mathbb F_n(x)-\mathbb F_n(x-h)+2\epsilon}{h}
 \right].
 \tag{44.1}
$$
不要求 $f$ 可微；单调时取左连续的密度值即可。也可分别用不同的左右窗口，在所有候选右窗口的下界中取最大，在所有候选左窗口的上界中取最小。因为 $\mathcal E_\epsilon$ 上的推导对每个合法点和窗口都成立，甚至在看完数据后挑窗口也不会增加这一事件的失败概率。

## 44.3 用同一事件给内点估计斜率误差

令 $\widehat f(x)$ 为凹包络的左斜率。凹性也让它夹在 $\widehat F$ 的右割线和左割线之间。若另知 $f$ 在 $[x-h,x+h]$ 上具有 Lipschitz 常数 $L$，两条**真**割线各自离 $f(x)$ 至多 $Lh/2$，这是将 $L|t-x|$ 在左或右一段平均得到的。由于 $\widehat F$ 与 $F$ 的最大差非增，得到
$$
 |\widehat f(x)-f(x)|\le \frac{2\epsilon}{h}+\frac{Lh}{2}
 \tag{44.2}
$$
（前提是 $\mathcal E_\epsilon$）。当 $L>0$ 且 $h=2\sqrt{\epsilon/L}$ 放得进区间时，右边等于 $2\sqrt{L\epsilon}$；若 $L=0$，可在该常值区域内尽量取大窗口。代入上一节的 $\epsilon$，固定置信水平下得一个内点的 $n^{-1/4}$ 误差界。它是通过统一 CDF 带和朴素割线得到的可核证充分界，不是对单调密度估计器最精细的点态渐近刻画。

## 44.4 左端点不只是把内点公式换成 $x=0$

若真密度在 0 右连续且 $0<f(0+)<\infty$，第一个样本记为 $X_{(1)}$。$\widehat F$ 凹且从 $(0,0)$ 出发，第一个样本处至少为 $1/n$，所以
$$
 \widehat f(0+)\ge \frac{\widehat F(X_{(1)})}{X_{(1)}}\ge
 \frac1{nX_{(1)}} .
 \tag{44.3}
$$
而 $F(t/n)=f(0+)t/n+o(1/n)$，故对固定 $t>0$，
$$
 \mathbb P(nX_{(1)}>t)=[1-F(t/n)]^n\longrightarrow e^{-f(0+)t}.
$$
取 $t=1/[f(0+)+\eta]$，任何 $\eta>0$ 下估计端点超过 $f(0+)+\eta$ 的概率的下极限至少为 $1-\exp[-f(0+)/(f(0+)+\eta)]$，严格为正。于是这个未经修正的端点估计不依概率收敛到真端点密度。它与累计分布一致估计不矛盾：可以把一小片质量压在很窄的开头区间里，带来很大的斜率，却只令累计曲线改动很小一点。

## 习题

<div data-mb-exercise="ch44-ex01">

**练习 44.1。** 给定 $h=1/5$，经验分布在 $x-h,x,x+h$ 处分别为 $7/20,11/20,13/20$，且已核验 $\mathcal E_\epsilon$，$\epsilon=1/50$。计算（44.1）的真密度区间。

</div>

<div data-mb-exercise="ch44-ex02">

**练习 44.2。** 在 $x$ 左右有足够空间，已知 $L=2$、$\epsilon=1/100$。求使（44.2）右侧最小的窗口和界。若边界使这个窗口放不下，需要怎么改？

</div>

<div data-mb-exercise="ch44-ex03">

**练习 44.3。** 若真密度在整个 $[0,1]$ 为 1，证明在 $\mathcal E_\epsilon$ 上对所有 $x\in[a,1-a]$（$0<a\le1/2$），$\widehat f(x)$ 离 1 的误差至多为 $2\epsilon/a$。

</div>

<div data-mb-exercise="ch44-ex04">

**练习 44.4。** 对均匀分布，用（44.3）给出 $\mathbb P(\widehat f(0+)>2)$ 的下极限的一个显式正下界。

</div>

<div data-mb-exercise="ch44-ex05">

**练习 44.5。** 对固定 $\delta\in(0,1)$ 和 $a\in(0,1)$，取递减密度 $f_a(x)=1-\delta+(\delta/a)1_{\{0\le x\le a\}}$。写出累计分布与均匀分布的统一距离，解释为什么只给类似 CDF 的小误差，不能由此限制左端密度最大值。

</div>
