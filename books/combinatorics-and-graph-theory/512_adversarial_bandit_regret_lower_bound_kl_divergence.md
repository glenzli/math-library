# 第五百一十二章　多臂反馈的信息下界：当只有一只手臂更好时，需要多少尝试才能识别它？

指数权重结合重要性加权可以适应部分反馈，但相对于完全信息专家预测，上界额外出现了与动作个数有关的因子。是否可以通过更聪明的策略，把更多动作只当作普通专家来处理，而仍保持完全信息时的后悔尺度？本章从一个带有略微不同平均损失的二元随机模型构造困难实例。我们先固定一个基准环境，再考虑第 $j$ 个动作比其它动作略好的环境。若算法在基准环境中很少尝试某个动作，便无法获得足够统计信息来区分它是否真正更好。通过相对熵的链式展开以及用总变差控制期望差异，就能精确将这种信息不足转化成后悔量，得到任意多臂算法都必须面对的 $\Omega(\min(T,\sqrt{nT}))$ 下界。

## 512.1 隐藏的较优动作

设 $n\ge2,T\ge1$。选取 $0<\varepsilon\le1/4$，构造 $n+1$ 个环境。基准环境 0 中，所有时刻、所有动作的互相独立损失均服从参数 $1/2$ 的 Bernoulli 分布。环境 $j\in\{1,\ldots,n\}$ 则令动作 $j$ 在每轮的损失独立服从参数 $1/2-\varepsilon$ 的 Bernoulli 分布，其它动作仍独立服从参数 $1/2$ 的 Bernoulli 分布；所有时刻和动作之间依旧独立。

Bernoulli 参数就是期望损失，所以环境 $j$ 中动作 $j$ 略优。算法不知道真实环境，只能按照部分反馈规则在每轮选择动作并观察这一动作的损失。损失矩阵可以在算法运行之前整张随机生成，独立于算法内部随机数，因此仍然是固定输入模型的一种随机输入分布，并非观测每轮实际动作后才设计损失。

令 $N_j=\sum_{t=1}^T\mathbf1_{\{I_t=j\}}$，为尝试动作 $j$ 的次数，记 $\mathbb E_0,\mathbb E_j$ 为在相应环境中联合考虑损失与算法随机数的期望。条件于抽样前的历史及抽到的动作，本轮损失期望等于该动作的环境均值，因此在环境 $j$，

$$
 \mathbb E_j\sum_t\ell_{t,I_t}=T/2-\varepsilon\mathbb E_j N_j.
$$

而固定动作 $j$ 的累计期望损失为 $T(1/2-\varepsilon)$。最佳固定动作的实际累计损失不超过该动作 $j$ 的累计损失，因此

$$
 \mathbb E_j R_T\ge\varepsilon(T-\mathbb E_j N_j).
 \tag{512.1}
$$

我们只需证明至少一些可能的较优动作无法被尝试足够多次。

## 512.2 相对熵、总变差与期望差异

对有限结果集合上的概率分布 $P,Q$，定义相对熵

$$
 D(P\Vert Q)=\sum_{\omega:P(\omega)>0}
 P(\omega)\log\frac{P(\omega)}{Q(\omega)}.
$$

若 $Q$ 在 $P$ 正支持处取零，则定义为 $+\infty$。总变差距离为

$$
 \operatorname{TV}(P,Q)
 =\frac12\sum_\omega|P(\omega)-Q(\omega)|.
$$

令 $A=\{\omega:P(\omega)>Q(\omega)\}$，由于两分布总质量都为 1，正负差值绝对量相等，所以 $\operatorname{TV}(P,Q)=P(A)-Q(A)$。对于取值于 $[0,T]$ 的函数 $f$，

$$
 |\mathbb E_P f-\mathbb E_Q f|\le T\operatorname{TV}(P,Q).
 \tag{512.2}
$$

证明：求和 $\sum_\omega f(\omega)(P(\omega)-Q(\omega))$ 的上界，可把 $P-Q$ 为正的项乘以 $T$ 而去掉负项，从而上界为 $T(P(A)-Q(A))$；交换两分布可得到另一个方向。

**引理 512.1（有限分布的 Pinsker 不等式）**　对上述分布，

$$
 \operatorname{TV}(P,Q)\le\sqrt{\tfrac12 D(P\Vert Q)}.
 \tag{512.3}
$$

**证明**　若相对熵无穷则结论显然；否则 $P$ 的支持包含于 $Q$ 的支持。对任何子集 $B$ 聚合相对熵项。记 $p=P(B),q=Q(B)$，在 $p,q>0$ 时，条件分布归一化后可写成

$$
 \sum_{\omega\in B}P(\omega)\log\frac{P(\omega)}{Q(\omega)}
 =p\log\frac pq+pD(P(\cdot\mid B)\Vert Q(\cdot\mid B))
 \ge p\log\frac pq.
$$

条件相对熵非负来自 $\log x\le x-1$，因为在条件分布的正支持上求和 $P'(\omega)\log(Q'(\omega)/P'(\omega))$，上界是 $\sum_{\omega:P'>0} Q'(\omega)-1\le0$。$p=0$ 的组贡献按零处理；若 $q=0$ 则有限相对熵迫使 $p=0$。对 $A=\{P>Q\}$ 与其补集分别聚合，得到 $D(P\Vert Q)\ge d(p\Vert q)$，其中 $p=P(A),q=Q(A)$，

$$
 d(p\Vert q)=p\log(p/q)+(1-p)\log((1-p)/(1-q)).
$$

固定 $q\in(0,1)$，此二元相对熵作为 $p\in(0,1)$ 的函数在 $p=q$ 时函数值与一阶导数均为零，二阶导数为 $1/p+1/(1-p)\ge4$。比较二次函数 $2(p-q)^2$，两者的差为凸函数且在 $q$ 处值与导数为零，故 $d(p\Vert q)\ge2(p-q)^2$。端点 $p=0,1$ 通过连续极限成立；$q=0,1$ 则有限相对熵下必有 $p=q$。代入 $p-q=\operatorname{TV}(P,Q)$ 就得到（512.3）。

## 512.3 观测历史上的相对熵

先假定算法是确定性历史规则，即每轮动作由此前已经观测到的动作和损失唯一确定。记 $P_0,P_j$ 为基准与相应环境中全部观测历史的联合分布。实际上我们也可以让动作由固定历史条件分布抽取，只要这些分布不依赖未知环境，下面的计算仍成立。

观测历史 $\omega$ 的概率可按每轮动作的条件概率与观察损失的条件概率的乘积写出。由于在两个环境中给定同一历史时算法的动作规则相同，动作概率项在概率比 $P_0(\omega)/P_j(\omega)$ 中完全相消。与基准不同的损失概率项只在抽到动作 $j$ 的时刻出现。取对数展开为各轮和，再对基准环境取期望，每个抽到动作 $j$ 的时刻的下一观测损失都服从参数 $1/2$ 的 Bernoulli，因此

$$
 D(P_0\Vert P_j)
 =\mathbb E_0 N_j\,
     d\big(\operatorname{Ber}(1/2)\Vert\operatorname{Ber}(1/2-\varepsilon)\big).
 \tag{512.4}
$$

这里所有可能观察的损失值在两环境中均有正概率，且确定性动作规则相同，因此概率比可在共同的正支持上计算。对于任意随机算法，可以先固定其内部随机数，将其视为确定性历史规则；全部下界会对每个这样的规则成立，最后再对内部随机数平均，所以无需为随机算法共同观察历史里的隐藏随机状态另作假设。

二元相对熵可直接计算：

$$
 \begin{aligned}
 d\big(\operatorname{Ber}(1/2)\Vert\operatorname{Ber}(1/2-\varepsilon)\big)
 &=\tfrac12\log\frac{1/2}{1/2-\varepsilon}
   +\tfrac12\log\frac{1/2}{1/2+\varepsilon}\\
 &=-\tfrac12\log(1-4\varepsilon^2)
 \le4\varepsilon^2.
 \end{aligned}
 \tag{512.5}
$$

最后一步使用 $-\log(1-x)=\int_0^x(1-t)^{-1}dt\le x/(1-x)$，而 $x=4\varepsilon^2\le1/4$，故 $-\frac12\log(1-4\varepsilon^2)\le(8/3)\varepsilon^2\le4\varepsilon^2$。

由式（512.2）、式（512.3）和式（512.4），因为 $N_j$ 是观测历史中的函数且 $0\le N_j\le T$，

$$
 \mathbb E_j N_j
 \le \mathbb E_0 N_j + T\varepsilon\sqrt{2\mathbb E_0 N_j}.
 \tag{512.6}
$$

这条式子刻画了识别一个较优动作的困难性：若在基准环境中没有对该动作进行足够尝试，那么即使实际环境中它的均值稍低，这两份观测历史的分布也相近，算法无法凭空产生许多额外对该动作的尝试。

## 512.4 平均较优动作与下界

在基准环境中每次恰选择一个动作，因此 $\sum_{j=1}^n\mathbb E_0 N_j=T$。对式（512.6）在全部可能较优动作 $j$ 上均匀平均，并应用 Cauchy–Schwarz，

$$
 \begin{aligned}
 \frac1n\sum_{j=1}^n\mathbb E_j N_j
 &\le \frac Tn
  +\frac{T\varepsilon\sqrt2}{n}
    \sum_j\sqrt{\mathbb E_0 N_j}\\
 &\le \frac Tn+T\varepsilon\sqrt{\frac{2T}n}.
 \end{aligned}
 \tag{512.7}
$$

选择

$$
 \varepsilon=\min\left(\frac14,\frac1{4\sqrt2}\sqrt{\frac nT}\right).
$$

它保证 $\varepsilon\sqrt{2T/n}\le1/4$。又 $n\ge2$ 使 $T/n\le T/2$，因此式（512.7）给平均尝试较优动作的次数至多 $3T/4$。代回式（512.1）得

$$
 \frac1n\sum_j\mathbb E_j R_T\ge \frac{\varepsilon T}{4}
 =\min\left(\frac T{16},\frac{\sqrt{nT}}{16\sqrt2}\right).
 \tag{512.8}
$$

迄今可以先按确定性规则证明这些式子。若算法随机化，固定内部随机数时以上平均下界与常数不变，损失分布本身也独立于内部随机数。因此将下界对内部随机数平均，仍对任意随机算法成立。

**定理 512.2（固定输入多臂后悔下界）**　对于 $n\ge2,T\ge1$ 的任意在线部分反馈算法，存在某条固定零一损失序列，使算法内部随机数的期望后悔至少为

$$
 \frac1{16\sqrt2}\min(T,\sqrt{nT}).
 \tag{512.9}
$$

**证明**　先均匀抽一个环境 $j$，再按该环境抽取完整零一损失序列，式（512.8）给共同期望后悔下界。由于完整损失矩阵只有有限多个取值，不论算法内部随机性，至少有一个固定损失矩阵能够使内部期望后悔达到共同平均下界。式（512.8）的右端不小于式（512.9）给出的量，因此成立。

本章结果说明部分反馈时动作数的平方根因子不可完全避免，与第 509 章完整信息中 $\sqrt{\log n}$ 的依赖不同。联合第 511 章的上界 $\sqrt{2nT\log n}$（也可用 $T$ 作为显然上界），上下界在对数因子以内吻合；本章并不声称已由该算法消掉这一额外的对数因子。

## 512.5 习题

<div data-mb-exercise="ch512-ex01">

设 $n=4,T=100$，环境 $j$ 中较优动作与其它动作的均值之差为 $1/10$，若算法对该动作的期望尝试次数为 30，则式（512.1）给出的期望后悔下界是多少？

</div>

<div data-mb-exercise="ch512-ex02">

计算 $P=(3/4,1/4)$ 与 $Q=(1/2,1/2)$ 的总变差距离、相对熵，并核对 Pinsker 不等式。

</div>

<div data-mb-exercise="ch512-ex03">

取 $\varepsilon=1/4$，计算 Bernoulli 相对熵 $d(\operatorname{Ber}(1/2)\Vert\operatorname{Ber}(1/4))$ 的精确值，验证其不超过 $4\varepsilon^2$。

</div>

<div data-mb-exercise="ch512-ex04">

给定 $n=2,T=8$，基准环境中的两动作期望尝试数为 $(6,2)$。取 $\varepsilon=1/8$，使用式（512.6）给两个较优环境各自的期望尝试数上界，并与 8 的显然上界取较小值。

</div>

<div data-mb-exercise="ch512-ex05">

证明若基准环境中的期望尝试数为 $a_j\ge0$，且 $\sum_j a_j=T$，则 $(1/n)\sum_j\sqrt{a_j}\le\sqrt{T/n}$。说明这一不等式为何使式（512.7）的平均界对于任意动作分配都成立。

</div>
