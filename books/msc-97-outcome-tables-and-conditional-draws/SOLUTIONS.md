# 习题解答

## 第一章

<div data-mb-solution="outcome-lesson-01-colors-answer" data-mb-for="outcome-lesson-01-colors">

**1.1** 六个具体编号均匀，红、绿、蓝的原像大小分别为 $4,1,1$，所以颜色概率为 $4/6=2/3,1/6,1/6$。不是红色有两个具体结果，概率 $2/6=1/3$。虽然有三个颜色标签，但原像大小不同，不能将三个概率都记成三分之一。

</div>

<div data-mb-solution="outcome-lesson-01-label-answer" data-mb-for="outcome-lesson-01-label">

**1.2** 标签出现三个，而具体结果总数五，若等可能，每类需 $5/3$ 张，不是整数，所以不可能。原有三角形、圆形、正方形数量 $2,2,1$，只能新增时最少的共同数量为二；给正方形增加一张即可得到 $2,2,2$。三个标签均等概率 $2/6=1/3$。原数量不等，至少要新增一张，所以此方案确为最少新增数。

</div>

<div data-mb-solution="outcome-lesson-01-pairs-answer" data-mb-for="outcome-lesson-01-pairs">

**1.3** 两行的数字分别是 $2,3,4,5$ 和 $3,4,5,6$。和为三的格是 $(1,2),(2,1)$，和为五的格是 $(1,4),(2,3)$，所以二者的概率都为 $2/8=1/4$。和为一没有格，概率零。命题 1.2 的计数在 $s=3$ 时为 $\min(2,2)-\max(1,-1)+1=2$，在 $s=5$ 时为 $\min(2,4)-\max(1,1)+1=2$，在 $s=1$ 时上界零而下界一，计数零。

</div>

<div data-mb-solution="outcome-lesson-01-square-answer" data-mb-for="outcome-lesson-01-square">

**1.4** 由 $r=4$ 的两段公式，$s=2,3,4,5,6,7,8$ 对应数量 $1,2,3,4,3,2,1$，总和 $16$ 恰等于格数。和为五时有四个具体结果，是唯一最多的取值，概率 $4/16=1/4$。两盒可能的和共有七个，不是每个和的概率都为七分之一。

</div>

<div data-mb-solution="outcome-lesson-01-records-answer" data-mb-for="outcome-lesson-01-records">

**1.5** 该次记录的红色频率为 $2/5$，理论红色概率为 $3/4$。频率是某次有限记录的比例，理论概率是在明确的均匀抽取模型下的比例。每次抽到红或蓝都有正概率，因此一个不同于理论比例的五次序列仍然可能发生，不能仅凭这一份不同的频率就断言计数模型错误。要有两次红色，在五个有序位置中选出两个位置，其余位置为蓝色，共有 $5\cdot4/2=10$ 个颜色序列（有序位置保留，两个红色位置的内部选取顺序不再重复计）。

</div>

## 第二章

<div data-mb-solution="outcome-lesson-02-compare-answer" data-mb-for="outcome-lesson-02-compare">

**2.1** 放回时两红概率 $4^2/6^2=4/9$，条件概率 $4/6=2/3$。不放回时两红概率 $4\cdot3/(6\cdot5)=2/5$，条件概率 $3/5$。第二种方案第一次已经用去一张红卡，类内卡片数量和剩余总数都减少了一，故它与放回方案不相同。

</div>

<div data-mb-solution="outcome-lesson-02-no-diagonal-answer" data-mb-for="outcome-lesson-02-no-diagonal">

**2.2** 四行四列划去四个对角格，剩 $12$ 格。两张红卡的不同编号顺序有 $2\cdot1=2$ 个红红格，两张蓝卡的不同编号也有两个蓝蓝格，因此颜色相同的具体结果共四格，概率 $4/12=1/3$。颜色相同不等于卡的编号相同；对角线只禁止同编号。

</div>

<div data-mb-solution="outcome-lesson-02-reverse-answer" data-mb-for="outcome-lesson-02-reverse">

**2.3** 总格数 $5\cdot4=20$。事件 $E$ 有 $3\cdot4=12$ 格，事件 $F$ 有 $2\cdot4=8$ 格，交集为三红行乘两蓝列，有 $3\cdot2=6$ 格（颜色不同不会碰到对角线）。所以 $P(F\mid E)=6/12=1/2$，$P(E\mid F)=6/8=3/4$。前者分母保留第一次红色的结果，后者保留第二次蓝色的结果，两条件并不一样。

</div>

<div data-mb-solution="outcome-lesson-02-constant-event-answer" data-mb-for="outcome-lesson-02-constant-event">

**2.4** 全红时 $P(E_1)=P(E_2)=P(E_1\cap E_2)=1$，满足 $1=1\cdot1$，故独立。全蓝时三个概率均为零，满足 $0=0\cdot0$，仍按定义独立。此时 $P(E_1)=0$，条件概率 $P(E_2\mid E_1)$ 无定义。把条件概率不变作为独立性的检查公式必须先有非零条件概率分母。

</div>

<div data-mb-solution="outcome-lesson-02-observe-answer" data-mb-for="outcome-lesson-02-observe">

**2.5** 已知第一次蓝色，剩三张全红，所以第二红概率为一；已知第一次红色，剩两红一蓝，所以为 $2/3$。在全部结果表中，先按第一次蓝或红分成两个互不相交的部分，则第二红事件概率由相应交集概率相加得到
$$
\frac14\cdot1+\frac34\cdot\frac23=\frac14+\frac12=\frac34.
$$
这是未给条件时的边际概率，不表示两个分支的概率都相等。错误在把两个分支加权平均后的结果误认为每一分支的值。

</div>
