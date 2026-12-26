# 习题解答

## 第一章

<div data-mb-solution="experiments-01-expand-and-forget-answer" data-mb-for="experiments-01-expand-and-forget">

**练习 1.1 解。** 每个新列的概率等于原读数的概率乘上相应标记的条件概率，因此新观测表为
$$
\begin{pmatrix}
1/4 & 1/2 & 1/6 & 1/12\\
1/12 & 1/6 & 1/2 & 1/4
\end{pmatrix}.
$$
从原试验加标记的核是
$$
\begin{pmatrix}
1/3 & 2/3 & 0 & 0\\
0 & 0 & 2/3 & 1/3
\end{pmatrix}.
$$
它的第一行只在原读数为 0 的两个列分配概率，第二行只在原读数为 1 的两个列分配概率。逆向用确定核 $(x,a)\mapsto x,\ (x,b)\mapsto x$，把每组的两个列概率相加，恢复原来的两行。两个试验因此等价。

</div>

<div data-mb-solution="experiments-01-binary-reversal-answer" data-mb-for="experiments-01-binary-reversal">

**练习 1.2 解。** 误差率 $p=1/8$，目标误差率 $q=3/8$。额外翻转的概率为
$$
t=\frac{q-p}{1-2p}=\frac{1/4}{3/4}=\frac13.
$$
所以核为
$$
\begin{pmatrix}
2/3&1/3\\
1/3&2/3
\end{pmatrix}.
$$
在真参数 0 时，模仿后的信号为 1 的概率是 $(7/8)(1/3)+(1/8)(2/3)=3/8$。在真参数 1 时，把 0 和 1 对换，得到报告为 0 的概率也为 $3/8$，两行均重现。

取均匀先验和猜错损失一。在两个试验中，跟随读数都是 Bayes 最优，所达到的风险分别是 $1/8$ 与 $3/8$。若 $\mathcal E_{3/8}$ 可以重现 $\mathcal E_{1/8}$，定理 1.4 给出的风险不等式将变成 $3/8\le 1/8$，故反向不成立。

</div>

<div data-mb-solution="experiments-01-one-prior-all-losses-answer" data-mb-for="experiments-01-one-prior-all-losses">

**练习 1.3 解。** 若重现核不存在，取定理 1.4 证明中分离目标 $Q$ 和全体可达数组 $S$ 的非零数组 $W$，使 $\langle W,S-Q\rangle\ge\|W\|_2^2>0$。设 $V_{\theta y}=W_{\theta y}/\pi(\theta)$，该数组因先验各坐标均正而有定义。令 $c=\max_{\theta,y}|V_{\theta y}|>0$，取行动集 $\mathcal Y$、损失 $\ell(\theta,y)=(V_{\theta y}+c)/(2c)$。直接报告目标读数时的先验平均风险，与式（1.3）中的目标数组对应。任一源规则 $S$ 的风险减去它，结果是
$$
\sum_{\theta,y}\pi(\theta)(S_{\theta y}-Q_{\theta y})\ell(\theta,y)
=\frac{\langle W,S-Q\rangle}{2c}>0.
$$
加常数的项随各行的质量相消，剩余正差还有共同下界 $\|W\|_2^2/(2c)$。这与对固定先验的 Bayes 风险不等式矛盾。

若先验全部集中在 $\theta_0$，任何试验的 Bayes 风险都为 $\min_a\ell(\theta_0,a)$。因为此时只计这一个状态的风险，忽略读数并实行固定的最优行动便取到下界。比如二元参数下，无观测试验在这种先验下与精确报告试验有相同的 Bayes 风险，但其常数读数无法重现两个不同的点质量。

</div>

<div data-mb-solution="experiments-01-incomparable-partitions-answer" data-mb-for="experiments-01-incomparable-partitions">

**练习 1.4 解。** 在 $\mathcal E$ 中，参数 1 和 2 都产生同一个读数。任意核在这两个参数下都给出同一模拟分布，而 $\mathcal F$ 把两状态报为不同数值。因此 $\mathcal E$ 无法重现 $\mathcal F$。类似地，$\mathcal F$ 在状态 0 和 2 上的读数相同，而 $\mathcal E$ 将它们分开，故反向也不能重现。

对于第一个方向，取先验在 1 和 2 上各放一半质量，行动为判断参数是否为 1，猜错损失一。$\mathcal F$ 在两状态下正好报告所要求的答案，风险为零。$\mathcal E$ 在两状态下给出同一读数，先验平均猜错率至少为 $1/2$，任意二元抽签都达到它。对于反向，取先验在 0 和 2 上各放一半质量，行动改为判断参数是否为 0。$\mathcal E$ 的风险为零，$\mathcal F$ 的风险为 $1/2$。

</div>

<div data-mb-solution="experiments-01-explicit-separating-loss-answer" data-mb-for="experiments-01-explicit-separating-loss">

**练习 1.5 解。** 设核把源读数 0 报成 1 的概率为 $u$，把源读数 1 报成 0 的概率为 $v$。在状态 0 和 1 下，最终误报的概率分别是
$$
a=\tfrac34u+\tfrac14(1-v),\qquad
b=\tfrac14(1-u)+\tfrac34v.
$$
因此 $a+b=1/2+(u+v)/2\ge 1/2$。从这一可达数组减去恒等数组，每行的两个坐标互为正负，平方距离为 $2(a^2+b^2)$。由于 $2(a^2+b^2)=(a+b)^2+(a-b)^2$，它至少为 $1/4$。取 $u=v=0$ 时，$a=b=1/4$，正好达到下界。任何 $u+v>0$ 都会使下界变大，所以唯一最近数组是未作改动的源分布表。

减去目标数组得
$$
W=\begin{pmatrix}-1/4&1/4\\ 1/4&-1/4\end{pmatrix}.
$$
此处 $c=\max_{\theta,y}|W_{\theta y}|=1/4$，规范化 $\ell=(W+c)/(2c)$ 得对角线损失零、非对角线损失一。均匀先验下，这正把源试验 $1/4$ 的最低误报风险和目标试验零风险分开。

</div>

## 第二章

<div data-mb-solution="experiments-02-binary-deficiency-answer" data-mb-for="experiments-02-binary-deficiency">

**练习 2.1 解。** 若 $p\le q$，第一章例题 1.3 给出精确重现核，所以缺陷为零。若 $p>q$，用恒等核保留读数，则在每个状态下，输出与目标的报告错误概率差为 $p-q$。总变差也是 $p-q$，所以缺陷至多取这个值。

取均匀先验，猜中损失零，猜错损失一。两个试验的 Bayes 风险分别为 $p,q$。定理 2.5 表明 $p\le q+\delta(\mathcal E_p,\mathcal E_q)$，得出所需下界。因此
$$
\delta(\mathcal E_p,\mathcal E_q)=\max\{p-q,0\}.
$$
该式也涵盖 $p=q$ 和端点 $p,q\in\{0,1/2\}$。

</div>

<div data-mb-solution="experiments-02-perfect-report-answer" data-mb-for="experiments-02-perfect-report">

**练习 2.2 解。** 任意模拟只得到一份各状态共用的分布 $r$，对状态 $\theta$ 的目标点质量 $\delta_\theta$，其总变差为
$$
\|r-\delta_\theta\|_{\mathrm{TV}}
=\tfrac12\bigl(1-r(\theta)+\sum_{s\ne\theta}r(s)\bigr)
=1-r(\theta).
$$
于是最坏状态的误差为 $1-\min_\theta r(\theta)$。因为各分量之和为一，最小分量至多为 $1/m$，且等号要求每个分量均为 $1/m$。最优核唯一给出均匀向量，缺陷为 $1-1/m$。反方向从精确参数读数映到常数，缺陷为零。$m=1$ 时两值都为零。

均匀先验下，任意不看数据的猜法猜中概率都为 $1/m$，而观察到真参数可以总猜中。因此 Bayes 风险差为 $1-1/m$，等于所求缺陷。

</div>

<div data-mb-solution="experiments-02-tight-triangle-answer" data-mb-for="experiments-02-tight-triangle">

**练习 2.3 解。** 练习 2.1 的公式给出
$$
\delta(\mathcal E_{1/2},\mathcal E_0)=1/2,\qquad
\delta(\mathcal E_{1/2},\mathcal E_{1/4})=1/4,\qquad
\delta(\mathcal E_{1/4},\mathcal E_0)=1/4.
$$
直达的误差为 $1/2$，和分两段的上界 $1/4+1/4$ 相同。反向排列时，每一段都从较小的误差率到较大的误差率，可以按例题 1.3 精确重现，三个单向缺陷均为零。

</div>

<div data-mb-solution="experiments-02-loss-range-answer" data-mb-for="experiments-02-loss-range">

**练习 2.4 解。** 只用固定读数时，总报 0 的先验平均损失为 $(2/3)\cdot1=2/3$，总报 1 的平均损失为 $(1/3)\cdot 2=2/3$。随机化只能在这两个相同的值之间作平均，所以 $b_{\mathcal E_*}=2/3$。

在 $\mathcal E_{1/4}$ 中，对读数 $y$，报告 0 和报告 1 对平均风险的贡献分别为 $(2/3)P_1(y)$ 和 $(2/3)P_0(y)$。当 $y=0$，$P_1(0)=1/4<3/4=P_0(0)$，应报 0。当 $y=1$，$P_0(1)=1/4<3/4=P_1(1)$，应报 1。两种读数各贡献 $(2/3)(1/4)$，所以 $b_{\mathcal E_{1/4}}=1/3$。

跟随真实信号时，两状态的风险分别为 $2(1/4)=1/2$ 和 $1(1/4)=1/4$。跟随独立公平抽签模拟的信号时，风险变为 $2(1/2)=1$ 和 $1(1/2)=1/2$。它们的差分别是 $1/2$ 与 $1/4$。由例题 2.6，缺陷为 $1/4$，两状态的损失范围为 2 和 1，所以差值分别等于 $2\delta$ 与 $\delta$。按先验加权，两个差值的总和为 $(1/3)(1/2)+(2/3)(1/4)=1/3$，与 Bayes 风险差吻合。

</div>

<div data-mb-solution="experiments-02-incomparable-deficiencies-answer" data-mb-for="experiments-02-incomparable-deficiencies">

**练习 2.5 解。** 将两个试验的“是”和“否”分别编码为 1 与 0。在 $\mathcal E$ 中，状态 1 和 2 的输入读数同为 0。核把 0 模拟成 1 的概率设为 $r$。在目标 $\mathcal F$ 中，状态 1 要求报 1，状态 2 要求报 0，故两个状态的总变差分别为 $1-r$ 与 $r$，较大者至少为 $1/2$。取 $r=1/2$，对 $\mathcal E$ 输入为 1 时固定输出 0。在状态 0 输入为 1，目标也是 0，这时总变差为零。三个状态的最大值因此为 $1/2$，达到下界。

反过来，在 $\mathcal F$ 中状态 0 和 2 的输入同为 0，但 $\mathcal E$ 要求状态 0 报 1、状态 2 报 0。用同样的两点计算，任何核的最大误差至少为 $1/2$。输入为 0 时模拟公平位，输入为 1 时固定输出 0，仍可使最大误差恰为 $1/2$，所以反向缺陷同为 $1/2$。

</div>
