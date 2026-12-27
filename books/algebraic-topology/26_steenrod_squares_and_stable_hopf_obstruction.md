# 第二十六章　悬挂以后杯积已经消失，平方运算还能认出什么

把空间悬挂之后，常常只剩下几次上同调的生成元，正次数类之间的杯积甚至全为零。于是，只比较上同调环，可能把本来不同的附着图认作同一个空间。上一章的模二 Bockstein 提供了一次仍能跨越维数读信息的办法；这一章把它放进 Steenrod 平方，用射影空间练习运算，再看复射影平面的附着映射为何即使反复悬挂也不能消失。

## 26.1　先分清平方运算的指标与类的次数

本章引用 Steenrod 平方的经典存在定理，**不**从头构造杯积高阶同伦。所用结论可见 [Hatcher，《Algebraic Topology》§4.L](https://pi.math.cornell.edu/~hatcher/AT/ATch4.4.pdf#page=69)。对模二类 $\alpha\in H^d(X;\mathbb F_2)$，第 $i$ 个运算记作 $\operatorname{Sq}^i\alpha\in H^{d+i}(X;\mathbb F_2)$。这里 $d$ 表示输入次数、$i$ 表示升几次，二者不必相同。以下只需要这些性质：

1. 各 $\operatorname{Sq}^i$ 可加，并与连续映射的拉回交换。
2. $\operatorname{Sq}^0\alpha=\alpha$，$\operatorname{Sq}^i\alpha=0$ 若 $i>d$，而 $\operatorname{Sq}^d\alpha=\alpha^2$。
3. 乘积规则（Cartan 公式）为
   $$
   \operatorname{Sq}^i(\alpha\smile\gamma)
   =\sum_{j=0}^{i}\operatorname{Sq}^j\alpha\smile\operatorname{Sq}^{i-j}\gamma .
   \tag{26.1}
   $$
4. 约化悬挂同构 $\sigma:\widetilde H^d(X;\mathbb F_2)\to\widetilde H^{d+1}(\Sigma X;\mathbb F_2)$ 与每个 $\operatorname{Sq}^i$ 交换。
5. $\operatorname{Sq}^1=\beta_2$，其中 $\beta_2$ 正是上一章的模四提升连接。

即时例子是：一维类的 $\operatorname{Sq}^1$ 等于杯平方；二维类的 $\operatorname{Sq}^2$ 才一定是杯平方。若将二维类悬挂为三维，原来的 $\operatorname{Sq}^2$ 仍会搬过去，却不再是这个三维类的杯平方。

## 26.2　Cartan 公式把一个生成元的读数传播到全环

**命题 26.1（射影空间的公式）。** 取整数 $n\ge1$ 及 $i,j\ge0$。对上一章 $\mathbb{RP}^n$ 的一次生成元 $x$，有
$$
\operatorname{Sq}^i(x^j)=\binom ji x^{j+i},
\tag{26.2}
$$
二项系数在 $i>j$ 时取零，随后模二约化；超过顶维的幂取零。对 $\mathbb{CP}^n$ 的二次生成元 $u$，则
$$
\operatorname{Sq}^{2i}(u^j)=\binom ji u^{j+i},
\qquad \operatorname{Sq}^{2i+1}(u^j)=0 .
\tag{26.3}
$$

**证明。** 把所有次数的输出形式相加，记总平方为 $\operatorname{Sq}=\sum_{i\ge0}\operatorname{Sq}^i$；对固定输入截断条件使和有限。Cartan 公式说它把乘积送到乘积。对 $x$ 仅有 $\operatorname{Sq}(x)=x+x^2$，因此 $\operatorname{Sq}(x^j)=(x+x^2)^j$；取规定的输出次数得到（26.2）。

复射影空间每个偶次至多一个胞腔，各奇次没有胞腔。以一张复超平面的模二对偶为 $u$，横截 $j$ 张复超平面并用复射影 $j$ 平面在一点配对，与上一章的实射影计算平行，得到 $H^*(\mathbb{CP}^n;\mathbb F_2)=\mathbb F_2[u]/(u^{n+1})$。奇次为零，故 $\operatorname{Sq}^1u=0$，最高平方 $\operatorname{Sq}^2u=u^2$，其余正次数为零。于是总平方是 $u+u^2$，展开并按输出次数归类即得（26.3）。$\square$

维数参数 $n=0$ 时，两种射影空间都只是一个点；其上同调只有零次的 $\mathbb F_2$，没有正次生成元。此时 $\operatorname{Sq}^0$ 是恒等，所有正次平方运算均为零。

例如 $\operatorname{Sq}^1(x^3)=x^4$，也与（25.4）的模四计算一致；而在复射影空间，$\operatorname{Sq}^2(u^2)=0$，并不是把 $u^2$ 右乘一个 $u$ 就结束，因为 Cartan 中的两个同度贡献模二抵消了。

## 26.3　一个不会被悬挂抹掉的附着

**定理 26.2（悬挂后的区分）。** 对每个 $s\ge1$，$\Sigma^s\mathbb{CP}^2$ 与 $S^{2+s}\vee S^{4+s}$ 有同构的普通模二上同调环，但不可能同伦等价。Hopf 附着映射 $\eta:S^3\to S^2$ 的任意正次悬挂都不零伦。

**证明。** 悬挂同构给这两个空间在正次数只有 $2+s,4+s$ 各一个生成元。由于 $2(2+s)>4+s$，所有正次杯积都为零，故它们的环一样。令前者的低次数生成元为 $\sigma^s u$，由悬挂相容和最高平方性质，
$$
\operatorname{Sq}^2(\sigma^s u)=\sigma^s(u^2)\ne0.
\tag{26.4}
$$
后者的低次生成元却由坍缩高维球的投影 $S^{2+s}\vee S^{4+s}\to S^{2+s}$ 拉回。由自然性，其平方等于低维球相应运算的拉回，而低维球在 $4+s$ 次的群为零。若两个空间同伦等价，非零的低次生成元必须对应，而且运算须相容，矛盾。

为看清附着地图，取 $\mathbb{CP}^2$ 的特征映射 $D^4\subset\mathbb C^2\to\mathbb{CP}^2$：
$$
(z_1,z_2)\ \longmapsto\
[z_1:z_2:\sqrt{1-|z_1|^2-|z_2|^2}] .
$$
内部对应末坐标非零的复二维图；边界对应末坐标为零的 $\mathbb{CP}^1$，附着映射即 $(z_1,z_2)\mapsto[z_1:z_2]$ 的 Hopf 映射。这说明 $\mathbb{CP}^2$ 是其映射锥。约化悬挂与映射锥相容（将附着盘写成锥，再用与圆的砸积），所以若 $\Sigma^s\eta$ 零伦，则它的映射锥同伦等价于两张所述球面的楔和。前面的平方计算排除了这一步。$\square$

这里使用了一个基本分工：杯积环先给候选，稳定上同调运算再检验附着。普通正次杯积在这个例子中确已消失，但消失不等于附着本身零伦。

## 26.4　习题

<div data-mb-exercise="ch26-ex01">

**1.** 对 $\mathbb{RP}^6$ 分别算 $\operatorname{Sq}^i(x^3)$ 与 $\operatorname{Sq}^i(x^4)$ 的所有正次结果，指出哪些项因二项系数为偶数而零，哪些项因顶维截断而零。

</div>

<div data-mb-exercise="ch26-ex02">

**2.** 在 $\mathbb{CP}^4$ 分别计算 $u^2$ 和 $u^3$ 的总平方；特别区分 $\operatorname{Sq}^2(u^2)$ 与 $\operatorname{Sq}^4(u^2)$。

</div>

<div data-mb-exercise="ch26-ex03">

**3.** 在 $\mathbb{RP}^4\times\mathbb{CP}^2$ 令 $x,u$ 分别从两个投影拉回。算 $\operatorname{Sq}^2(x^2u)$ 并说明两份可能的非零项为何不能相消。

</div>

<div data-mb-exercise="ch26-ex04">

**4.** 设 $s\ge1$。证明任意连续映射 $f:\Sigma^s\mathbb{CP}^2\to S^{2+s}$ 在 $H^{2+s}(-;\mathbb F_2)$ 上的拉回都为零。据此说明低维球 $\Sigma^s\mathbb{CP}^1$ 不能是这一空间的收缩像。

</div>

<div data-mb-exercise="ch26-ex05">

**5.** $\mathbb{CP}^2$ 和 $S^2\vee S^4$ 在悬挂前的普通模二环可用杯积区分。说明悬挂一次后原平方去了哪里，并用所得到的运算区分 $\Sigma\mathbb{CP}^2$ 与 $S^3\vee S^5$。

</div>

[本章习题解答](SOLUTIONS.md#第二十六章)
