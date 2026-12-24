# 第三十二章　CRPS 的信息投影、可靠性与分辨率分解

两个概率预报可能有相同的平均分数，但误差来源截然不同：一个能辨认不同情境却把概率报偏，另一个始终报告总体分布，看似校准却没有区分当日情况的信息。此前的 Brier 分数讨论了单个二元事件，此处把整条累计分布的评分拆开，得到连续分级概率评分 CRPS 的可靠性、分辨率与总体不确定性，并证明新增信息究竟能为最佳分布预报降低多少期望损失。

## 32.1 随机预报与条件分布的版本

设实际读数 $Y$ 落在固定区间 $[A,B]$，$A<B$；随机预报 $F$ 是支撑于同一区间的累计分布函数，并假设 $(\omega,x)\mapsto F_\omega(x)$ 联合可测。限制区间只是为简化可积性及条件分布版本的问题。记 $\mathcal G$ 为某组可用于预报的信息，$F$ 对 $\mathcal G$ 可测（每个坐标如此）。对固定阈值 $x$，二元事件为 $Z_x=\mathbf1_{\{Y\le x\}}$。

**引理 32.1（条件分布函数的共同版本）。** 存在联合可测函数 $C_\mathcal G(\omega,x)$，几乎每个 $\omega$ 上是一个支撑于 $[A,B]$ 的累计分布函数，满足对每个确定 $x$，
$$
 C_\mathcal G(x)=\mathbb E(Z_x\mid\mathcal G)\qquad\text{几乎必然}.
 \tag{32.1}
$$

**证明。** 在所有有理阈值 $q$ 上先选择条件期望版本。由于有理点可数，关于每一对有理点的单调关系、值在 $[0,1]$ 内及两端区间外的零一值，可以同时在一个概率一事件上成立。再对每个有理 $q$ 选定一列严格大于它且递减至它的有理数 $q_m$；由条件单调收敛，条件期望沿该列递减到 $q$ 处的版本。因此可在同一个概率一事件上保证有理点的右极限等于现值。定义任意实 $x$ 处的值为大于 $x$ 的有理点取值之下确界；所得函数单调、右连续，在有理点与原版本一致，区间外取零或一。在例外零事件上取任意固定支撑于区间的分布函数即可。由可数下确界构造可知联合可测；对每个确定实 $x$，取有理递减列至 $x$，再次使用条件单调收敛，得到（32.1）。这不要求先假定条件密度存在。

## 32.2 CRPS 在给定信息下的最佳预报

按[第十章](10_pinball_interval_scores_and_quantile_crps.md)的累计分布评分约定（分数越小越好），
$$
 S(F,Y)=\int_A^B(F(x)-Z_x)^2\,dx .
$$
区间外两项相同，故无需另外积分。记 $C(x)=C_\mathcal G(x)$，$H(x)=P(Y\le x)$ 是总体边缘分布。

**命题 32.2（固定信息下的平方投影）。** 对任何 $\mathcal G$ 可测的预报 $F$，
$$
 \mathbb E S(F,Y)=\mathbb E S(C,Y)+
 \mathbb E\int_A^B(F(x)-C(x))^2\,dx .
 \tag{32.2}
$$
所以信息 $\mathcal G$ 下的最优分布预报是条件分布 $C$。在忽略概率零事件的意义下，它是唯一最优累计分布函数。

**证明。** 在任意确定阈值，把误差写成 $(F-C)+(C-Z_x)$。由于 $F,C$ 对 $\mathcal G$ 可测而 $\mathbb E(C-Z_x\mid\mathcal G)=0$，交叉项期望为零。于是
$$
 \mathbb E(F-Z_x)^2=\mathbb E(F-C)^2+\mathbb E(C-Z_x)^2.
$$
两边积分；所有量有界且区间有限，Fubini 合法，即得（32.2）。若最后一项为零，则几乎每个 $\omega$ 的 $F,C$ 在 Lebesgue 几乎每个阈值上相等。两个右连续累计分布函数在有限区间内几乎处处相等，则在每个内部点及左端点都相等（取右侧相等点递减逼近），右端点和区间外的值固定，故是相同的累计分布函数。这给唯一性。

## 32.3 将平均分数拆成三项

**定义 32.3（可靠性、分辨率与不确定性）。** 对 $\mathcal G$ 和该信息下的候选预报 $F$，定义
$$
 \begin{aligned}
 \mathsf{UNC}&=\int_A^B H(x)(1-H(x))\,dx,\\
 \mathsf{RES}_{\mathcal G}&=\int_A^B\mathbb E(C(x)-H(x))^2\,dx,\\
 \mathsf{REL}_{\mathcal G}(F)&=\int_A^B\mathbb E(F(x)-C(x))^2\,dx .
 \end{aligned}
$$
第一项只依赖总体；第二项反映信息能否分辨当前条件分布与总体分布；第三项反映实际使用的信息下，预报与条件分布的平方偏差。

**定理 32.4（CRPS 的精确分解）。**
$$
 \mathbb E S(F,Y)=\mathsf{UNC}-\mathsf{RES}_{\mathcal G}
 +\mathsf{REL}_{\mathcal G}(F).
 \tag{32.3}
$$

**证明。** 对固定 $x$，全方差公式给
$$
 H(x)(1-H(x))=\mathbb E[C(x)(1-C(x))]
                   +\operatorname{Var}(C(x)).
$$
第一项为校准预报 $C$ 的期望二元平方分数：条件于 $\mathcal G$，$Z_x$ 是成功率 $C(x)$ 的 Bernoulli 变量。第二项等于 $\mathbb E(C(x)-H(x))^2$，因为 $\mathbb EC(x)=H(x)$。积分后得 $\mathbb E S(C,Y)=\mathsf{UNC}-\mathsf{RES}_{\mathcal G}$；再用（32.2）补入可靠性误差，即得（32.3）。

若选择 $\mathcal G$ 为由随机预报自身所有有理阈值生成的信息（简称 $\sigma(F)$），则 $\mathsf{REL}_{\sigma(F)}(F)=0$ 恰当 $F$ 给出的整条分布等于仅用该预报信息得到的真实条件分布，这称为分布自动校准。若只比较总体均值 $\mathbb EF(x)=H(x)$，两者仍可能在每个实际场景中失准；边际平均校准明显更弱。

**例题 32.5（分辨不同场景却报偏）。** 设两种情境 $G=0,1$ 各占一半，实际值只可能是零或二。在情境零、情境一中，$Y=0$ 的概率分别为 $0.8,0.2$。对任意 $0\le x<2$，总体 $H(x)=0.5$，条件 $C(x)$ 两情境分别为 $0.8,0.2$。而实际预报则分别报 $0.6,0.4$。所以
$$
 \mathsf{UNC}=2(0.25)=0.50,\quad
 \mathsf{RES}_{\mathcal G}=2(0.09)=0.18,\quad
 \mathsf{REL}_{\mathcal G}(F)=2(0.04)=0.08.
$$
平均 CRPS 为 $0.40$；直接报告总体分布时为 $0.50$；改为真正的情境条件分布时可降到 $0.32$。预报既有分辨能力，又有可靠性误差，不能用单个校准图遮去其中一方。

## 32.4 新增信息能带来多少最优评分增益

**定理 32.6（嵌套信息下的增益恒等式）。** 若 $\mathcal G\subseteq\mathcal H$，各自的条件累计分布为 $C_\mathcal G,C_\mathcal H$，则
$$
 \begin{aligned}
 \mathsf{RES}_{\mathcal H}-\mathsf{RES}_{\mathcal G}
 &=\mathbb E\int_A^B(C_\mathcal H(x)-C_\mathcal G(x))^2\,dx\\
 &=\mathbb E S(C_\mathcal G,Y)-\mathbb E S(C_\mathcal H,Y).
 \end{aligned}
 \tag{32.4}
$$
两个差都非负。它们为零恰当两份条件分布几乎必然相同。

**证明。** 对每个确定阈值，迭代条件期望给 $\mathbb E(C_\mathcal H(x)\mid\mathcal G)=C_\mathcal G(x)$，因为两者都是同一事件的条件概率。拆开 $C_\mathcal H-H=(C_\mathcal H-C_\mathcal G)+(C_\mathcal G-H)$ 后，交叉项条件期望为零；积分得到第一行。另一方面，$C_\mathcal G$ 也对 $\mathcal H$ 可测，对它应用（32.2）的 $\mathcal H$ 版本得到第二行。若非负积分为零，则由命题 32.2 的右连续性论证，两份条件累计分布几乎必然相同；反之显然成立。

**推论 32.7（仅按预报分组与使用额外情景）。** 对原预报 $F$，若 $\mathcal G=\sigma(F)$、$\mathcal H$ 还含其他情景信息，则
$$
 \mathbb ES(F,Y)-\mathbb ES(C_\mathcal H,Y)
 =\mathsf{REL}_{\mathcal G}(F)+
 \mathbb E\int_A^B(C_\mathcal H-C_\mathcal G)^2\,dx .
$$

**证明。** 将左侧拆成原预报相对于 $C_\mathcal G$ 的评分差，以及 $C_\mathcal G$ 相对于 $C_\mathcal H$ 的评分差，依次用（32.2）和（32.4）即得。

后一项是确实增加信息才可达到的改进。对同一预报做任意确定的再校准函数，不会创造其原来没有的情境信息。更灵活的拟合若在同一数据上表现更好，还需额外验证才能说明获得了真正的期望评分增益。

## 32.5 小结：评分差可以定位信息与校准两种贡献

连续分级概率评分是阈值二元平方分数的积分，因此条件概率的平方投影和全方差公式自然给出三项精确分解。条件分布是给定信息下的最佳整条预报，嵌套信息增加的分辨率等于最佳评分改进。下一章将讨论一种看似直接的做法：逐个阈值只按该阈值原概率重新校准，却发现这些分别正确的概率未必能组成一条合法分布函数。

## 习题

[查看本章题解](SOLUTIONS.md#第三十二章)

<div data-mb-exercise="ch32-ex01">

**练习 32.1。** 若 $Y$ 只取零或三，$P(Y=0)=1/4$，求总体不确定性 $\mathsf{UNC}$ 和报告总体分布时的平均 CRPS。

</div>

<div data-mb-exercise="ch32-ex02">

**练习 32.2。** 延续例题 32.5，假如实际预报反过来分别报 $0.2,0.8$，计算可靠性误差和平均 CRPS，并比较只报总体分布的情形。

</div>

<div data-mb-exercise="ch32-ex03">

**练习 32.3。** 证明若 $\mathcal H$ 完全揭晓 $Y$，则 $\mathsf{RES}_{\mathcal H}=\mathsf{UNC}$，最优平均 CRPS 为零；说明 $\mathcal H$ 在实际预报时是否可用的重要性。

</div>

<div data-mb-exercise="ch32-ex04">

**练习 32.4。** 若 $Y\sim\operatorname{Unif}(0,1)$，无情境信息，求 $\mathsf{UNC}$。若信息是 $Y<1/2$ 的指示量，求给定该信息的最优平均 CRPS 及分辨率。

</div>

<div data-mb-exercise="ch32-ex05">

**练习 32.5。** 对任何两个嵌套信息 $\mathcal G\subseteq\mathcal H$，证明条件分布差的平方积分至多为 $B-A$。若差为零，为什么不能仅凭这一结论就证明 $\mathcal G=\mathcal H$？

</div>
