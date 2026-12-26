# 第二章　一步预测会出现多大的误差

最新事故年度的累计金额是 $80$，用较早的三行可以预测下一格为 $120$。实际支付到下一年时，它可能偏离这个数。偏离一部分来自新行自己会波动，另一部分来自历史行估计出的增长倍数也会波动。要分别计算这两项，需要先说明作平均时哪些记录固定，哪些记录仍随重复观测变化。

## 2.1　把同一发展年龄的起点固定下来

在[第一章](01_development_triangle_and_chain_ladder.md)的累计三角形中，固定一个发展年龄 $k<J$。令 $\mathcal F_{i,k}=\sigma(C_{i,0},\ldots,C_{i,k})$，即事故年度 $i$ 到年龄 $k$ 的历史。假设各事故年度的整个过程相互独立，并满足麦克模型在此年龄的条件矩
$$
\mathbb E[C_{i,k+1}\mid\mathcal F_{i,k}]=f C_{i,k},
\qquad
\operatorname{Var}(C_{i,k+1}\mid\mathcal F_{i,k})=\sigma^2 C_{i,k},
\tag{2.1}
$$
其中 $f$ 与 $\sigma^2\ge0$ 对这个年龄的各行相同。换到其他发展年龄，这两个参数可以变化。这里的三角形金额非负且累计不减，所以在有正暴露的年龄，条件均值模型要求 $f\ge1$。不要求指定下一格的分布形状。[Mack（1993）](https://www.cambridge.org/core/journals/astin-bulletin-journal-of-the-iaa/article/distributionfree-calculation-of-the-standard-error-of-chain-ladder-reserve-estimates/E8D207F9A4DCE30300A76780FE510437)

取由日历观察范围决定的一组训练行，另取一个不在训练组中的待预测行。把所有这些行的年龄 $k$ 历史合并为 $\mathcal G$。令训练行和新行的起始金额为 $x_i,x_*$，下一年龄金额记 $Y_i,Y_*$。给定 $\mathcal G$ 时各起始金额已知。由行独立性，给定 $\mathcal G$ 时下一年龄的金额条件独立，并保持（2.1）的各行条件矩。为看到这一点，对每行各取一个年龄 $k$ 的历史事件和一个有界的下一年龄函数。在历史事件的交上对这些函数的乘积求积分，由行独立性等于各行积分的乘积。将每个函数换成它在自己的历史下的条件期望，保持各行积分不变。历史事件的交生成 $\mathcal G$，故由单调类定理，函数乘积在 $\mathcal G$ 下的条件期望等于各行条件期望的乘积。

当 $x_i=0$ 时，条件均值与方差均为零，所以 $Y_i=0$ 几乎必然。下文的训练和只计入正暴露行，记其个数为 $m$，起始金额之和为 $S$。由于选取条件只依赖 $\mathcal G$，删去零暴露不会用到下一列的值。

## 2.2　发展因子的方差可以从同年龄残差估计

**定理 2.1（一步发展因子的方差）。** 若 $S>0$，链梯因子 $\widehat f=\sum_iY_i/S$ 满足
$$
\mathbb E[\widehat f\mid\mathcal G]=f,\qquad
\operatorname{Var}(\widehat f\mid\mathcal G)=\frac{\sigma^2}{S}.
\tag{2.2}
$$
若 $m\ge2$，则
$$
\widehat\sigma^2=\frac1{m-1}\sum_i\frac{(Y_i-x_i\widehat f)^2}{x_i}
\tag{2.3}
$$
对 $\sigma^2$ 条件无偏。

**证明。** 写 $\varepsilon_i=Y_i-fx_i$。其条件均值为零，条件方差为 $\sigma^2 x_i$，不同训练行的误差在给定 $\mathcal G$ 时不相关。因此 $\widehat f-f=\sum_i\varepsilon_i/S$ 的条件均值为零、方差为 $\sigma^2 S/S^2=\sigma^2/S$。又有
$$
\sum_i\frac{(Y_i-x_i\widehat f)^2}{x_i}
=\sum_i\frac{\varepsilon_i^2}{x_i}
-\frac{(\sum_i\varepsilon_i)^2}{S}.
\tag{2.4}
$$
第一项的条件期望为 $m\sigma^2$，第二项的为 $\sigma^2$。相减后除以 $m-1$，即得所求条件期望。

只有一条正暴露配对时，$\widehat f$ 仍能计算，但该行的残差恰为零，且式（2.3）的自由度为零。只有零暴露配对时，同一年龄的增长倍数也无法用这些数据估计。

## 2.3　新行的过程波动和因子估计波动

**定理 2.2（一步条件预测均方误差）。** 假定 $S>0$。取 $\widehat Y_*=x_*\widehat f$，则
$$
\mathbb E[(Y_*-\widehat Y_*)^2\mid\mathcal G]
=\sigma^2\left(x_*+\frac{x_*^2}{S}\right).
\tag{2.5}
$$
若 $m\ge2$，将（2.3）代入（2.5）右侧，得到对该条件均方误差的条件无偏估计。

**证明。** 将预测误差写成 $(Y_*-f x_*)-x_*(\widehat f-f)$。给定 $\mathcal G$，两项都中心化，相互独立。第一项来自新行，条件方差为 $\sigma^2 x_*$。第二项来自训练行估计的因子，由（2.2）得到条件方差 $x_*^2\sigma^2/S$，故相加即得（2.5）。右侧括号内的数由 $\mathcal G$ 决定，因此可以用条件无偏的（2.3）估计。

若进一步给定已经观测的训练下一列，即给定 $\mathcal H=\mathcal G\vee\sigma((Y_i)_i)$，估计的因子已固定。由于给定 $\mathcal G$ 时新行的下一年龄金额与训练下一列独立，加入训练下一列信息不改变新行的条件矩。因此
$$
\mathbb E[(Y_*-x_*\widehat f)^2\mid\mathcal H]
=\sigma^2 x_*+x_*^2(\widehat f-f)^2.
\tag{2.6}
$$
对 $\mathcal H$ 条件下的结果再给定 $\mathcal G$ 求期望，会恢复（2.5）。式（2.5）中的第二项平均了重复观察训练下一列引起的波动，式（2.6）的第二项随这一次估出的因子而变。两式都只处理同一个发展年龄的下一格。

**例题 2.3（年龄零的预测）。** 沿用第一章的赔款三角形。三条训练配对的 $x_i$ 为 $100,150,50$，$\widehat f=3/2$，依次产生残差 $0,-15,15$。所以 $S=300$，$\widehat\sigma^2=(225/150+225/50)/2=3$。对起点为 $80$ 的新行，预测下一年龄累计金额 $120$，用（2.5）估计一步均方误差为
$$
3\left(80+\frac{80^2}{300}\right)=304.
$$
其中 $240$ 来自新行的过程方差，$64$ 来自因子估计的波动。年龄 $2$ 到 $3$ 只有一对数据，该年龄可以计算发展因子，残差无法给出其过程方差。

## 习题

<div data-mb-exercise="chain-ladder-02-age-one">

**练习 2.1。** 对第一章三角形的年龄 $1$ 到 $2$，计算训练残差、$\widehat\sigma^2$，以及对起点 $90$ 的新行的一步均方误差估计。

</div>

<div data-mb-exercise="chain-ladder-02-conditioning">

**练习 2.2。** 两条训练行的起点为 $1,4$，新行起点为 $1$。对这三行，令 $Y=3x+\sqrt{x}\,\varepsilon$，其中三个 $\varepsilon$ 独立且等概率取 $\pm1$。枚举训练下一列的四种情况，计算 $\widehat f$ 的条件方差与新行误差的（2.5）。若两条训练行都取 $\varepsilon=1$，求给定这次训练观测后的（2.6）。

</div>

<div data-mb-exercise="chain-ladder-02-one-pair">

**练习 2.3。** 某年龄训练配对是 $(0,0),(25,30)$。求因子估计并说明为何（2.3）不能计算。若另外知道该年龄的 $\sigma^2=2$，分别求新行起点为 $0$ 和 $4$ 时的下一年龄预测及（2.5）的均方误差。

</div>

<div data-mb-exercise="chain-ladder-02-optimal-weights">

**练习 2.4。** 给定 $\mathcal G$，在所有 $\sum_i a_i=1$ 的线性无偏估计 $\sum_i a_iY_i/x_i$ 中，证明链梯权重的条件方差最小。对起点 $100,150,50$，比较等权和链梯权重的方差。

</div>

<div data-mb-exercise="chain-ladder-02-common-factor">

**练习 2.5。** 把（2.5）扩展到用同一估计因子预测两条新行在同一年龄的下一格。设两行起点分别为 $x_a,x_b$，且都独立于训练行及彼此。给定所有行的年龄 $k$ 历史，求两条预测误差的条件协方差与误差之和的条件均方误差。在 $x_a=80,x_b=40,S=300,\widehat\sigma^2=3$ 时，计算两个量的代入估计。

</div>
