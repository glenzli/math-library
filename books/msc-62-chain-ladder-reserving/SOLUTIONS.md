# 习题解答

## 第一章　从赔款发展三角形估计尚未支付的金额

<div data-mb-solution="chain-ladder-01-complete-answer" data-mb-for="chain-ladder-01-complete">

**练习 1.1 解。** 从年龄 $0$ 到 $1$ 有两对，故 $\widehat f_0=(90+70)/(60+40)=8/5$。从年龄 $1$ 到 $2$ 只有最早一行有两列，故 $\widehat f_1=108/90=6/5$。第 $1$ 行从 $70$ 预测至 $70(6/5)=84$，追加额为 $14$。第 $2$ 行先从 $50$ 预测至 $80$，再到 $96$，追加额为 $46$。合计追加额为 $60$，最早一行已达到指定的终点。

</div>

<div data-mb-solution="chain-ladder-01-weighting-answer" data-mb-for="chain-ladder-01-weighting">

**练习 1.2 解。** 链梯因子为 $(100+180)/(50+150)=7/5$。两行的比率是 $2$ 和 $6/5$，等权平均给出 $8/5$。对起点为 $40$ 的新行，两种方法分别预测 $56$ 和 $64$。历史配对起点合计为 $200$，所以两种方法对历史组的预测合计分别为 $200(7/5)=280$ 和 $200(8/5)=320$。实际总和为 $280$，恰等于链梯预测的历史合计。

</div>

<div data-mb-solution="chain-ladder-01-zero-answer" data-mb-for="chain-ladder-01-zero">

**练习 1.3 解。** 第一种数据的总起始金额是 $20$，总后续金额是 $30$，故因子为 $3/2$。$(0,0)$ 配对对两个总和都没有贡献。第二种数据的起点和终点之和均为零，任意倍数乘起点都给零，因而数据无法决定因子。第三种数据的后续金额合计为 $5$，起点合计仍为零，任何有限因子乘零都保持零。这对从零转正的赔付与以当前累计金额作比例起点的假设不相容。

</div>

<div data-mb-solution="chain-ladder-01-maturity-answer" data-mb-for="chain-ladder-01-maturity">

**练习 1.4 解。** 年龄 $0$ 的行预测年龄 $2$ 金额为 $60(3/2)(6/5)=108$，所以追加 $48$。年龄 $1$ 的行预测 $60(6/5)=72$，所以追加 $12$，两行合计追加 $60$。先合计再只乘最后一个因子会得到 $120(6/5)=144$，追加额为 $24$。这种算法漏掉了第一行从年龄 $0$ 到 $1$ 的一步。

</div>

<div data-mb-solution="chain-ladder-01-calendar-answer" data-mb-for="chain-ladder-01-calendar">

**练习 1.5 解。** 最早一行先乘 $g_1$ 再乘 $g_2$，给出 $(10,20,20)$。第二行只来得及乘 $g_2$，给出 $(10,10)$。第三行只有 $(10)$。因此 $\widehat f_0=(20+10)/(10+10)=3/2$，$\widehat f_1=20/20=1$。最新一行实际会先乘 $g_3=2$，再乘 $g_4=1$，达到 $20$。链梯预测则是 $10(3/2)(1)=15$。同样从年龄 $0$ 到 $1$，前两行分别乘 $g_1,g_2$，第三行实际乘 $g_3$。增长依赖支付日历年度，同一个发展年龄的各行不具有共同因子。

</div>

## 第二章　一步预测会出现多大的误差

<div data-mb-solution="chain-ladder-02-age-one-answer" data-mb-for="chain-ladder-02-age-one">

**练习 2.1 解。** 训练配对为 $(150,180),(210,231)$，$S=360$，故 $\widehat f=411/360=137/120$。第一条的预测是 $685/4$，第二条是 $959/4$，因此残差为 $35/4,-35/4$。只有一个残差自由度，从而
$$
\widehat\sigma^2=\left(\frac{35}{4}\right)^2\left(\frac1{150}+\frac1{210}\right)=\frac78.
$$
新行的一步点预测为 $90(137/120)=411/4$，其均方误差估计为
$$
\frac78\left(90+\frac{90^2}{360}\right)=\frac{1575}{16}.
$$

</div>

<div data-mb-solution="chain-ladder-02-conditioning-answer" data-mb-for="chain-ladder-02-conditioning">

**练习 2.2 解。** 训练起点合计为 $S=5$，条件矩给出 $f=3$、$\sigma^2=1$。两条训练行的误差依次为 $\varepsilon_1,2\varepsilon_2$，所以 $\widehat f=3+(\varepsilon_1+2\varepsilon_2)/5$。按两个符号都为正、先正后负、先负后正、都为负的顺序，$\widehat f$ 的取值为 $18/5,14/5,16/5,12/5$，各有概率 $1/4$。它们离 $3$ 的平方距离平均为 $(9+1+1+9)/(4\cdot25)=1/5$。

新行的过程方差为 $1$，给定起点历史的均方误差为 $1+1/5=6/5$。给定本次训练的两个符号都为正以后，估计因子已经是 $18/5$。新行的真实条件均值仍为 $3$、方差仍为 $1$，因此平方误差的条件期望是 $1+(18/5-3)^2=34/25$。

</div>

<div data-mb-solution="chain-ladder-02-one-pair-answer" data-mb-for="chain-ladder-02-one-pair">

**练习 2.3 解。** 唯一有效的配对给 $\widehat f=30/25=6/5$，它的拟合残差为零。此时 $m=1$，式（2.3）的分母为零。起点 $x_*=0$ 时，下一年龄金额几乎必然为零，预测和均方误差也都为零。起点 $x_*=4$ 时，预测为 $4(6/5)=24/5$。用题给的 $\sigma^2$ 而非当前残差计算，式（2.5）为 $2(4+16/25)=232/25$。

</div>

<div data-mb-solution="chain-ladder-02-optimal-weights-answer" data-mb-for="chain-ladder-02-optimal-weights">

**练习 2.4 解。** 每个 $Y_i/x_i$ 的条件期望是 $f$，条件方差为 $\sigma^2/x_i$。给定 $\mathcal G$ 后各比率不相关。于是权重合计为一就给出无偏性，条件方差为 $\sigma^2\sum_i a_i^2/x_i$。由 Cauchy–Schwarz 不等式，
$$
1=\left(\sum_i (a_i/\sqrt{x_i})\sqrt{x_i}\right)^2
\le\left(\sum_i\frac{a_i^2}{x_i}\right)S.
$$
取 $a_i=x_i/S$ 达到等号。若 $\sigma^2>0$，这些权重是唯一的方差最小解，因为等号要求两个向量成比例，且权重总和固定。若 $\sigma^2=0$，所有这些估计的方差都为零。题给暴露的等权方差为 $\sigma^2(1/100+1/150+1/50)/9=11\sigma^2/2700$，链梯权重方差为 $\sigma^2/300=9\sigma^2/2700$。

</div>

<div data-mb-solution="chain-ladder-02-common-factor-answer" data-mb-for="chain-ladder-02-common-factor">

**练习 2.5 解。** 写 $\Delta=\widehat f-f$，$\varepsilon_a=Y_a-f x_a$，$\varepsilon_b=Y_b-f x_b$。给定包含两条新行历史的 $\mathcal G$，三者都中心化，两个新行误差彼此独立，且它们各自与 $\Delta$ 独立。实际预测误差为 $\varepsilon_a-x_a\Delta$ 和 $\varepsilon_b-x_b\Delta$，所以协方差只剩因子估计的一项，
$$
\operatorname{Cov}(Y_a-x_a\widehat f,Y_b-x_b\widehat f\mid\mathcal G)
=x_a x_b\frac{\sigma^2}{S}.
$$
误差之和是 $\varepsilon_a+\varepsilon_b-(x_a+x_b)\Delta$，故它的条件均方误差为 $\sigma^2[(x_a+x_b)+(x_a+x_b)^2/S]$。代入题给数值，协方差估计为 $3(80)(40)/300=32$，均方误差估计为 $3(120+120^2/300)=504$。两条行各自独立，预测误差却共享同一个估计因子。

</div>
