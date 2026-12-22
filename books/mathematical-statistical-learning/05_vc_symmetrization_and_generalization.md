# 第五章　两份样本如何控制看过数据才选出的规则

用门槛分类时，训练可以在看完全部带标签的纸条之后再选门槛。第一章对固定规则给出的尾界，不能直接套给这个取决于样本的赢家；对所有实数门槛逐一做并集估计，又会得到一个无穷的计数。第四章的计数只有在观测点固定后才管用。办法是再引入一份独立样本，先用两份样本之间的偏差控制总体平均的误差，再对已经摆在桌上的纸条随机交换归属。

## 5.1 先找出把误差估错的那条规则

设 $(\mathcal Z,\mathcal A)$ 是可测空间，$P$ 是其上的概率分布，$Z_1,\ldots,Z_n$ 相互独立且同服从 $P$，其中 $n\ge1$。设 $\mathcal L$ 是事先给定的非空可数族，其元素 $\ell:\mathcal Z\to\{0,1\}$ 都可测；有限族也包括在内。对每条 $\ell$ 记
$$
P\ell=\mathbb E[\ell(Z_1)],\qquad
P_n\ell=\frac1n\sum_{i=1}^n \ell(Z_i),\qquad
\Delta_n=\sup_{\ell\in\mathcal L}|P_n\ell-P\ell|.
$$
可数性保证这个上确界可测。增长函数 $\Pi_{\mathcal L}$ 沿用定义 4.1，只是将标记写成 $0,1$，这不会改变可实现模式的数目。

**引理 5.1（用独立副本代替总体平均）。** 另取独立于原样本、同样由 $n$ 个独立 $P$ 观测组成的副本，记其经验平均为 $P_n'\ell$。若 $\varepsilon>0$ 且 $n\varepsilon^2\ge2$，则
$$
\Pr(\Delta_n>\varepsilon)
\le2\Pr\left(\sup_{\ell\in\mathcal L}|P_n\ell-P_n'\ell|>\varepsilon/2\right).
$$

**证明。** 固定 $\mathcal L$ 的一个枚举。在 $\Delta_n>\varepsilon$ 上，选第一条满足 $|P_n\ell-P\ell|>\varepsilon$ 的规则 $\ell_*$。 这项选择可测，因为选中某个枚举位置由它和前面有限个位置的比较决定。固定原样本后，$\ell_*$ 是确定的，副本均值的方差为 $(P\ell_*)(1-P\ell_*)/n\le1/(4n)$。由对偏差平方用 Markov 不等式，
$$
\Pr\bigl(|P_n'\ell_*-P\ell_*|>\varepsilon/2\mid Z_1,\ldots,Z_n\bigr)
\le \frac1{n\varepsilon^2}\le\frac12.
$$
因此给定原样本为上述坏样本，副本至少有一半机会把 $\ell_*$ 的平均估在 $\varepsilon/2$ 内。此时 $|P_n\ell_*-P_n'\ell_*|>\varepsilon/2$。对原样本积分，就得引理。这里不能先让 $\ell_*$ 看见副本，否则固定原样本之后并没有一条确定的规则可用于方差计算。

## 5.2 每对纸条掷一次公平硬币

**定理 5.2（增长函数的一致偏差界）。** 在上述设定下，对每个 $\varepsilon>0$，
$$
\Pr(\Delta_n>\varepsilon)
\le \min\{1,\;4\Pi_{\mathcal L}(2n)\exp(-n\varepsilon^2/8)\}.
$$

**证明。** 将原样本和副本配成有序对 $(Z_i,Z'_i)$。取独立的公平符号 $\sigma_i\in\{-1,+1\}$，与两份样本独立；当 $\sigma_i=-1$，交换第 $i$ 对内的两个观测。因为每对观测独立同分布，而且不同对也独立，交换后两列的联合分布与原来相同。因此
$$
\sup_{\ell\in\mathcal L}|P_n\ell-P_n'\ell|
\quad\text{与}\quad
\sup_{\ell\in\mathcal L}
\left|\frac1n\sum_{i=1}^n\sigma_i\bigl(\ell(Z_i)-\ell(Z'_i)\bigr)\right|
$$
同分布。

现固定两份观测，只随机取符号。不同规则的 $2n$ 项标记模式最多 $\Pi_{\mathcal L}(2n)$ 种。对任一固定模式，令 $a_i=\ell(Z_i)-\ell(Z'_i)\in\{-1,0,1\}$，则对任意实数 $s$，
$$
\mathbb E_\sigma\exp\left(s\sum_i\sigma_i a_i\right)
=\prod_i\cosh(sa_i)\le
\exp\left(\frac{s^2}{2}\sum_i a_i^2\right)\le \exp(ns^2/2).
$$
这里 $\cosh v\le e^{v^2/2}$ 由幂级数逐项比较：$(2k)!\ge 2^k k!$。对 $s>0$ 用 Markov 不等式，取 $s=u$ 得 $\Pr_\sigma(\sum_i\sigma_i a_i>nu)\le e^{-nu^2/2}$；对相反符号同样估计，故绝对值尾概率至多 $2e^{-nu^2/2}$。对全部模式用并集界、取 $u=\varepsilon/2$，再对两份观测积分，得到
$$
\Pr\left(\sup_{\ell\in\mathcal L}|P_n\ell-P_n'\ell|>\varepsilon/2\right)
\le 2\Pi_{\mathcal L}(2n)e^{-n\varepsilon^2/8}.
$$
若 $n\varepsilon^2\ge2$，由引理 5.1 乘上 $2$。若 $n\varepsilon^2<2$，则 $4\Pi_{\mathcal L}(2n)e^{-n\varepsilon^2/8}\ge4e^{-1/4}>1$，取概率上界 $1$ 即可。两个范围合起来正好得到所示界。

如果 $\mathcal H$ 是二值分类器，$\ell_h(x,y)=\mathbf 1\{h(x)\ne y\}$ 是零一损失，则 $\Pi_{\mathcal L}(m)=\Pi_{\mathcal H}(m)$。固定带标签观测后，每个位置从预测标签到损失值的对应是双射，故模式数不会增加；反过来，对任一输入序列都给它们配相同的标签，即取回原模式数。若 $\operatorname{VC}(\mathcal H)=d$ 且 $1\le d\le 2n$，由定理 4.3，以至少 $1-\delta$ 的概率有
$$
\Delta_n\le r_n(\delta)=
\sqrt{\frac8n\left(\log\frac4\delta+d\log\frac{2en}{d}\right)}
\qquad(0<\delta<1).
$$
$d=0$ 时去掉维数项；需要最紧的本章计数时，可直接用 $\log(4\Pi_{\mathcal L}(2n)/\delta)$。这个界对二值损失成立；分类器的 VC 维本身不是一般实值损失的增长函数。

## 5.3 把同一个保证交给样本挑选的赢家

**推论 5.3（近似经验极小的风险）。** 设 $\widehat\ell$ 是从 $\mathcal L$ 中作出的可测选择，满足
$$
P_n\widehat\ell\le\inf_{\ell\in\mathcal L}P_n\ell+\eta,\qquad \eta\ge0.
$$
对每个 $r\ge0$，在事件 $\Delta_n\le r$ 上，
$$
P\widehat\ell-\inf_{\ell\in\mathcal L}P\ell\le 2r+\eta.
$$

**证明。** 对同一份样本，在共同事件上依次有 $P\widehat\ell\le P_n\widehat\ell+r\le\inf_{\ell}P_n\ell+\eta+r$。又因每条规则 $P_n\ell\le P\ell+r$，取下确界便得结果，不需要总体最优规则存在。事实上，在二值损失下，经验风险只取 $\{0,1/n,\ldots,1\}$ 中的值，故其最小值能达到；若需要可测地选一个精确经验极小解，可选择枚举中首次达到最小值的那条规则。

**例题 5.4（门槛不必避开原子的分布）。** 在 $\mathcal Z=\mathbb R$ 上，对任意分布 $P$，要同时估计所有 $P((-\infty,t])$。先只取有理 $t$ 的规则 $\ell_t(z)=\mathbf 1_{\{z\le t\}}$，其增长函数是 $m+1$，由定理 5.2 得
$$
\Pr\left(\sup_{t\in\mathbb Q}|P_n\ell_t-P\ell_t|>\varepsilon\right)
\le \min\{1,\ 4(2n+1)e^{-n\varepsilon^2/8}\}.
$$
固定任意实数 $t$，选有理数 $t_k\downarrow t$。集合 $(-\infty,t_k]$ 向下缩到 $(-\infty,t]$，概率测度和任何经验测度在这一下降列上的值都收敛。故每个实数门槛的误差是有理门槛误差的极限，两种上确界相等。这不要求 $P$ 连续，也没有忽略恰好等于 $t$ 的观测。若用从左往右逼近的门槛，极限反而会漏掉 $t$ 处的点质量。

## 5.4 样本上完全不错，可以数得更直接

**定理 5.5（经验零误差的单侧界）。** 在定理 5.2 的设定下，若 $0<\varepsilon\le1$ 且 $n\varepsilon\ge8$，则
$$
\Pr\bigl(\exists\ell\in\mathcal L:\ P_n\ell=0,\ P\ell>\varepsilon\bigr)
\le \min\{1,\ 2\Pi_{\mathcal L}(2n)2^{-n\varepsilon/2}\}.
$$
若类中有一条总体风险为零的规则，任一精确经验极小解几乎必然具有零经验风险，因此可用此界控制它的总体风险。这是可实现情形；不要求每个有噪声的分类问题都满足该条件。

**证明。** 在左侧事件上，按枚举选第一条见证 $\ell_*$，令 $p=P\ell_*>\varepsilon$。固定原样本后，$\operatorname{Var}(P_n'\ell_*)\le p/n$。副本的平均低于 $\varepsilon/2$ 时，它偏离 $p$ 至少 $p/2$，该事件的概率至多 $4/(np)\le1/2$。因而左侧概率至多是「有一条规则在原列零误差、在副本列至少出错 $n\varepsilon/2$ 次」的概率的两倍。

再使用独立公平符号对每一对观测随机交换。给定两列观测及一个标记模式：若有一对的两个标记都是 $1$，原列不可能零误差；否则设有 $k$ 对恰好一个标记为 $1$。若想使原列零误差，这 $k$ 个 $1$ 都必须分到副本侧，概率是 $2^{-k}$，而副本误差数恰为 $k$。所以目标事件为零，或者概率至多 $2^{-n\varepsilon/2}$。对所有模式并集并取平均，再乘上之前的 $2$，给出结果。总体风险为零的规则在有限次抽样中几乎必然一次也不出错，最后一个断言随即成立。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（只数真正不同的符号）。** 在定理 5.2 的交换步骤中，固定一个标记模式。设 $n$ 对中恰有 $m$ 对的两个标签不同。用二项系数写出 $\Pr_\sigma(|\sum_i\sigma_i a_i|>nu)$ 的精确式，并在 $m>0$、$u>0$ 时给出指数界 $2\exp(-n^2u^2/(2m))$。当 $n=8,m=3,u=1/4$ 时，精确概率是多少？

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（两千条观测的门槛证书）。** 在例题 5.4 的设定下，取 $n=2000$。不用假设分布连续，证明以至少 $95\%$ 的概率，所有实数门槛的误差均不超过 $1/4$。给出使用增长函数精确计数时得到的 $95\%$ 置信半径公式。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（独立验证集可以条件化）。** 按任意方式从训练样本选出 $M\ge1$ 条候选零一损失，皆取值于事先固定的可数类，允许重复。验证集另有 $n\ge1$ 条从 $P$ 独立同分布地抽取的观测，并与训练集独立。证明以至少 $1-\delta$ 的概率，所有这 $M$ 条候选在验证集上的偏差不超过 $\sqrt{\log(2M/\delta)/(2n)}$，其中 $0<\delta<1$。然后构造一个只有一条候选、但复用训练集作验证会违背该结论的例子（可取 $n=10,\delta=1/4$）。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（可实现与一般界的差别）。** 输入为实数，真实标签由某一个固定的有理门槛分类器给出。候选为所有有理门槛分类器，取 $n=400$，按第一条经验风险最小的规则选择分类器。用定理 5.5 证明总体零一风险超过 $1/10$ 的概率小于 $1/100$，并比较对同一坏事件直接套定理 5.2 能给出的保证。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（可数并不意味容易估准）。** 令输入是一列独立的公平比特，取可数损失族 $\ell_j(z)=z_j$（第 $j$ 个坐标）。观测为独立同分布的输入序列。证明此族的 VC 维无穷，并且几乎必然对所有 $n\ge1$ 同时有 $\Delta_n=1/2$。

</div>
