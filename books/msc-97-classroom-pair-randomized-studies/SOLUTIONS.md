# 习题解答

## 配对班级与效应目标

<div data-mb-solution="classroom-pair-four-counterfactual-cells-answer" data-mb-for="classroom-pair-four-counterfactual-cells">

**1.1** 新活动给 $A$ 时差为 $72-55=17$；新活动给 $B$ 时差为 $63-60=3$。两者等概率，均值 $(17+3)/2=10$。对该均值的偏差为 $7,-7$，故方差为 $49$。两班潜在效应分别为 $12,8$，班级平均效应也是 $10$，尽管一次实际差只会是 $17$ 或 $3$。

</div>

<div data-mb-solution="classroom-pairs-independent-variance-answer" data-mb-for="classroom-pairs-independent-variance">

**1.2** 四种平均差为 $(1-2)/2=-1/2$、$(1+6)/2=7/2$、$(3-2)/2=1/2$、$(3+6)/2=9/2$。它们各有概率 $1/4$，均值为 $2$；方差是
$$
\frac{(5/2)^2+(3/2)^2+(3/2)^2+(5/2)^2}{4}=\frac{17}4 .
$$
命题 1.1 直接给出 $(1-3)^2/(4\cdot2^2)+(-2-6)^2/(4\cdot2^2)=68/16=17/4$，两者一致。

</div>

<div data-mb-solution="classroom-equal-size-two-estimators-answer" data-mb-for="classroom-equal-size-two-estimators">

**1.3** $N=2mn$，故人数权重 $n/N=1/(2m)$ 与班级权重一致，两个目标是同一个数。估计量中的共同因子 $2n/N=1/m$；在每对恰有一个班分配到新活动，所以该对在方括号中贡献的新活动均值减原活动均值恰为 $D_j$。因此 $\widehat\tau_S=m^{-1}\sum_j D_j=\widehat\tau_C$，不论安排如何。

</div>

<div data-mb-solution="classroom-unequal-size-random-denominator-answer" data-mb-for="classroom-unequal-size-random-denominator">

**1.4** 班级目标为 $(1+3)/2=2$，人数目标为 $(10\cdot1+30\cdot3)/40=5/2$。若事后按实际组内人数分别取平均，每个组在这个单对例子里只含一个班，因此两种安排得到的差就是 $1,3$，期望为 $2$，不等于人数目标。命题 1.2 按新活动实际组总变化量乘固定系数 $2/40$，原活动变化为零；两种实际估计值分别是 $2\cdot10/40=1/2$ 与 $2\cdot30\cdot3/40=9/2$，它们的等概率平均是 $5/2$。

</div>

<div data-mb-solution="classroom-spillover-violates-result-assumption-answer" data-mb-for="classroom-spillover-violates-result-assumption">

**1.5** 配对规则使 $z_A+z_B=1$。新活动给 $A$ 时，$Y_A=0,Y_B=2$；给 $B$ 时，$Y_A=2,Y_B=0$。无论哪个班得到新活动，采用新活动班减采用原活动班的实际差均为 $-2$。但是固定对方安排时自己的效应为零。结果依赖对方分配，不能写成第一章假定的仅依赖自身分配的两个潜在均值。故这不是命题 1.1 的反例，而是说明没有该结果假设时，实际差不能自动解释成直接效应。

</div>

## 精确随机化推断

<div data-mb-solution="classroom-signs-three-pairs-exact-answer" data-mb-for="classroom-signs-three-pairs-exact">

**2.1** $T_{\mathrm{obs}}=(2+1+3)/3=2$。三项都正，混合符号和的绝对值必小于总和六。八种组合只有全正与全负达到这个绝对值，所以 $p=2/8=1/4$。

</div>

<div data-mb-solution="classroom-signs-zero-pair-ties-answer" data-mb-for="classroom-signs-zero-pair-ties">

**2.2** $T_{\mathrm{obs}}=(1+1)/3=2/3$。前两项同号的安排（全正或全负）都达到这个值；第三项为零，不论其硬币是什么，统计量相同。故四个带符号安排达到最大值，$p=4/8=1/2$。第三枚硬币的两个结果在真实设计中仍各有概率 $1/2$，不能因为两者给出同一个数就少算。

</div>

<div data-mb-solution="classroom-signs-design-resolution-answer" data-mb-for="classroom-signs-design-resolution">

**2.3** 需要 $2/2^m\le0.05=1/20$，即 $2^m\ge40$。$2^5=32<40$，$2^6=64\ge40$，所以最少六对。取 $\delta=(1,\ldots,1)$（六项）且实际符号全正，只有全正、全负达到最大值，$p=2/64=1/32<0.05$。这只证明存在可能拒绝的支持点，不能说明在某个实际教学效应下有多大概率遇到该支持点。

</div>

<div data-mb-solution="classroom-signs-average-null-not-sharp-answer" data-mb-for="classroom-signs-average-null-not-sharp">

**2.4** 第一对不论安排均有 $D_1=2$，第二对均有 $D_2=-2$，所以四个实际支持点的统计量都是零。以两对实际符号全正为例，观察值组成 $\delta=(2,-2)$；重新排列虚拟符号，依次得到绝对平均值 $0,2,2,0$。任何其他实际安排也给 $|\delta_j|=2$，故虚拟分布相同：零与二各占 $1/2$。实际分布却在零处概率一。这是因为交换活动会改变每班真实的潜在结果，观察到的 $\delta$ 并非对所有备选安排都固定。

</div>

<div data-mb-solution="classroom-signs-distinct-binary-weights-answer" data-mb-for="classroom-signs-distinct-binary-weights">

**2.5** 令 $s_j=2b_j-1$、$b_j\in\{0,1\}$，带符号和为
$$
2(b_1+2b_2+4b_3+8b_4)-15.
$$
括号内是从零到十五的每个整数，各出现一次。因此和值为所有从 $-15$ 到 $15$ 的奇整数，每个出现一次；绝对值 $1,3,5,7,9,11,13,15$ 各出现两次。实际和 $1+2-4+8=7$，至少同样极端的绝对值有五个档位，每档两次，所以 $p=10/16=5/8$。

</div>
