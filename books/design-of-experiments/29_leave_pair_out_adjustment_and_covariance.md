# 第二十九章　借别的配对调整基线，为什么不偏却可能更吵

如果一对班级在开始时已经相差两分，测验结束后其中一个班更高，不宜把两分都算给新练习。但用这次试验的结果估计应扣掉多少基线差，又会使拟合系数和抽签相互牵连。一种做法是计算某对的调整时完全不用这一对的观测。本章证明这种做法为何能保住原来的平均效应，也算出它留下的一个风险：两对可以互相借数据，导致调整后的误差不再独立。

## 29.1　先用独立资料选好基线调整

沿用上一章的 $D_j=\mu_j+\epsilon_ja_j$ 和公平独立的 $\epsilon_j$。每个单位另有处理前测得的标量 $x_i$；在给定的单位与配对表上视为固定。令 $d_j=x_{i_j}-x_{k_j}$，则处理者减对照者的基线差为 $\epsilon_jd_j$。若 $\beta$ 在抽签前定好，调整后的估计为

$$
\widehat\tau(\beta)=\frac1m\sum_{j=1}^m(D_j-\beta\epsilon_jd_j)
=\tau+\frac1m\sum_{j=1}^m\epsilon_j(a_j-\beta d_j).
$$

它仍以 $\tau=m^{-1}\sum_j\mu_j$ 为期望，方差是 $m^{-2}\sum_j(a_j-\beta d_j)^2$。在 $\sum_j d_j^2>0$ 时，令 $\beta_\star=\sum_j a_jd_j/\sum_j d_j^2$，配方得

$$
V(\beta)-V(\beta_\star)
=\frac{\sum_j d_j^2}{m^2}(\beta-\beta_\star)^2 .
\tag{29.1}
$$

若全部 $d_j$ 都为零，扣除基线差本来就没有影响。$\beta_\star$ 涉及潜在响应，不能直接观测。可以用独立试测资料给出平方可积的估计 $\widehat\beta$。给定这份资料时，估计量的条件均值仍是 $\tau$；由全方差公式，正式试验的方差是 $V(\beta_\star)$ 加上 (29.1) 右边对试测资料取期望。这里不需要假定试测拟合恰巧无偏估出 $\beta_\star$；但拟合误差太大时，调整后反而可能比不调整更吵。

## 29.2　将被调整的这一整对留在拟合以外

没有独立试测时，可以用 $\widehat\beta_j$ 调整第 $j$ 对，要求它只使用其他对的观测和所有处理前固定资料。给定潜在响应表，这相当于 $\widehat\beta_j$ 是除了 $\epsilon_j$ 以外的所有签与其他独立辅助随机性的函数。以下可先条件于独立辅助随机性，并假设相应二阶矩存在。

**命题 29.1（留对调整的均值与交叉方差）。** 对
$$
\widehat\tau_{\rm loo}=\frac1m\sum_j(D_j-\widehat\beta_j\epsilon_jd_j),
\qquad c_j=a_j-\widehat\beta_jd_j,
$$
有 $\mathbb E\widehat\tau_{\rm loo}=\tau$。固定除 $\epsilon_j,\epsilon_k$ 以外的全部签及外加随机性，记
$$
\Delta_k\widehat\beta_j=
\frac{\widehat\beta_j(\epsilon_k=1)-\widehat\beta_j(\epsilon_k=-1)}{2}
\qquad(j\ne k),
$$
即仅翻第 $k$ 对的签时，第 $j$ 对调整系数的改变量的一半。则
$$
\operatorname{Var}(\widehat\tau_{\rm loo})=
\frac1{m^2}\left[
\sum_j\mathbb E c_j^2+
2\sum_{j<k} d_jd_k\,
      \mathbb E(\Delta_k\widehat\beta_j\,\Delta_j\widehat\beta_k)
\right].
\tag{29.2}
$$

**证明。** 给定第 $j$ 对之外的签和辅助随机性时，$c_j$ 固定而 $\epsilon_j$ 对称，所以 $\mathbb E(\epsilon_jc_j)=0$，对角平方的期望是 $\mathbb E c_j^2$。对两个不同的对，给定两对之外的全部资料，$c_j$ 只随 $\epsilon_k$ 变，$c_k$ 只随 $\epsilon_j$ 变。这样
$$
\mathbb E(\epsilon_jc_j\,\epsilon_kc_k\mid\text{其余资料})
=\mathbb E(\epsilon_kc_j\mid\text{其余资料})\,
 \mathbb E(\epsilon_jc_k\mid\text{其余资料}),
$$
因为两乘积因子分别只依赖独立公平的 $\epsilon_k$ 和 $\epsilon_j$。两个条件期望分别为 $-d_j\Delta_k\widehat\beta_j$、$-d_k\Delta_j\widehat\beta_k$。展开均值方差，再平均即可。∎

公式 (29.2) 是设计方差的恒等式，并不是说未观察到的对内反事实可以直接读取。它也没有说把同一对的一位成员留出去就够用：另一位成员的分配已经透露了整对的签。若把全部对拆为若干组，每组拟合都排除了本组签，则组内两对的交叉项为零；两组互相借数据时，组间交叉项仍要考虑。

## 29.3　两对的反例可以完整列出来

设两对均有 $\mu_j=0$、$a_j=d_j=1$，故 $D_j=\epsilon_j$。令 $\widehat\beta_1=D_2$、$\widehat\beta_2=D_1$。未调整时，均值为零，方差为 $1/2$；调整后变成
$$
\widehat\tau_{\rm loo}=\frac{\epsilon_1+\epsilon_2}{2}-\epsilon_1\epsilon_2.
$$
四张签给出 $0,1,1,-2$，均值仍是零，方差却为 $3/2$。两项调整后差值各有方差 $2$；若仍照独立配对忽略交叉项，会报 $1$ 而不是 $3/2$。这里使方差增大的不是留对操作破坏了随机化，而是拟合把同一个 $\epsilon_1\epsilon_2$ 同时写进了两个对。

实际需要简洁的设计不确定性评估时，可预先固定一个小幅调整，或者用独立试测估计并把正式抽签与试测分开分析。在使用留对或分组拟合时，设计无偏是第一道关；第二道关仍是调整精度和依赖结构，不应共用普通配对试验的独立方差式。

## 习题

<div data-mb-exercise="ch29-ex01">

两对有 $a=(1,3)$、$d=(1,1)$。分别计算不调整与最优固定调整的方差。若独立试测有 $\mathbb E(\widehat\beta-\beta_\star)^2=1/4$，求正式试验方差。

</div>

<div data-mb-exercise="ch29-ex02">

枚举第 29.3 节的四张签，直接算两个调整后差值的协方差，并用 (29.2) 核对。

</div>

<div data-mb-exercise="ch29-ex03">

仍取第 29.3 节的潜在响应，但改为 $\widehat\beta_1=D_2$、$\widehat\beta_2=-D_1$。计算协方差和最后均值方差。这说明交叉项可以是什么符号？

</div>

<div data-mb-exercise="ch29-ex04">

用前 $r$ 对来拟合一个系数，只用后 $m-r$ 对来估效应，设两批签独立且单位与配对固定。后半估计对哪个有限总体目标无偏？它是否自动估计全体 $m$ 对的平均效应？

</div>

<div data-mb-exercise="ch29-ex05">

令某对 $d_j=1$，用本对观测拟合 $\widehat\beta_j=D_j\epsilon_j$。求调整后的差值。写出一个这样的调整有偏的 $\mu_j$，指出与命题 29.1 的哪一项前提冲突。

</div>
