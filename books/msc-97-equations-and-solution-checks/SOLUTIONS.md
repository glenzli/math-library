# 习题解答

## 第一章

<div data-mb-solution="equation-check-01-balance-answer" data-mb-for="equation-check-01-balance">

**1.1** 方程 $5x+3=2x+12$。两边各拿掉两个未知块，对应同减 $2x$，得 $3x+3=12$；各拿掉三个单位块，对应同减 $3$，得 $3x=9$；将两边分成三组相等重量，对应同除非零常数 $3$，得 $x=3$。它属于非负重量允许范围，以原方程核对：左边 $5\cdot3+3=18$，右边 $2\cdot3+12=18$。变换可逆且验证正确，所以是唯一解。

</div>

<div data-mb-solution="equation-check-01-domain-answer" data-mb-for="equation-check-01-domain">

**1.2** 同减 $5$ 得 $2x=-4$，同除 $2$ 得 $x=-2$。在 $\mathbb R$ 上唯一解集 $\{-2\}$，在 $[0,\infty)$ 上解集是 $\{-2\}\cap[0,\infty)=\varnothing$。代数等式的变换在两集合上都正确，只是负数不允许当成非负重量。

</div>

<div data-mb-solution="equation-check-01-three-answer" data-mb-for="equation-check-01-three">

**1.3** 第一题减去 $2x-2$ 得 $2x=8$，未知项仍有非零系数，解集 $\{4\}$。第二题减去 $4x-2$ 得 $0=0$，未知项被完全消去，解集 $\mathbb R$。第三题减去 $4x-2$ 得 $0=8$，未知项也完全消去，但等式不成立，解集 $\varnothing$。

</div>

<div data-mb-solution="equation-check-01-parameter-answer" data-mb-for="equation-check-01-parameter">

**1.4** 原式等价于 $(t-2)x=0$。当 $t=2$，等式成为 $0=0$，所有实数满足；当 $t\ne2$，除以非零常数 $t-2$ 得 $x=0$，解集为 $\{0\}$。若一开始直接写 $x=0/(t-2)$ 不作讨论，就把分母为零时本来解集为全实数的情况漏掉了。

</div>

<div data-mb-solution="equation-check-01-create-answer" data-mb-for="equation-check-01-create">

**1.5** 同乘 $-2$ 得 $-2x=6$，再同加 $4x-1$ 得 $2x-1=4x+5$。两次都是命题 1.1 中的同解变换，所以唯一解仍为 $-3$；核对同解方程左右数值均为 $-7$。若只加在左边，则得到 $2x-1=6$，其唯一解为 $7/2$，不再有 $-3$。同解保证依靠改变两边而非改变某一边。

</div>

## 第二章

<div data-mb-solution="equation-check-02-factor-answer" data-mb-for="equation-check-02-factor">

**2.1** 允许集合为 $\mathbb R$。由零乘积，$x-1=0$ 或 $2x+6=0$，得到 $1,-3$。两者代入原式至少一个因子为零，故解集 $\{1,-3\}$。若先除以 $x-1$，只在 $x\ne1$ 分支有意义，得到 $-3$，漏掉 $x=1$。应补上独立分支 $x=1$，原式左边此时为零，成立。

</div>

<div data-mb-solution="equation-check-02-denominator-answer" data-mb-for="equation-check-02-denominator">

**2.2** 允许集合 $D=\mathbb R\setminus\{-2\}$。在该集合上 $x+2\ne0$，分式左边可化为 $(x-2)(x+2)/(x+2)=x-2$，故得到恒等式 $x-2=x-2$。这在所有允许数上成立，于是解集为 $\mathbb R\setminus\{-2\}$。虽然简化式在 $-2$ 处有意义，原分母却为零，不能将 $-2$ 添入解集。

</div>

<div data-mb-solution="equation-check-02-square-root-answer" data-mb-for="equation-check-02-square-root">

**2.3** 根号限制 $x+6\ge0$，即 $x\ge-6$；由于主平方根非负，原等式还要求 $x\ge0$。平方后 $x+6=x^2$，即 $(x-3)(x+2)=0$，候选为 $3,-2$。$-2$ 满足根号的存在条件但右侧符号不符合，故剔除。$3$ 可代入 $\sqrt{3+6}=3$，是唯一解。

</div>

<div data-mb-solution="equation-check-02-multiply-answer" data-mb-for="equation-check-02-multiply">

**2.4** 新方程可写为 $(x-2)(x-3)=0$，实数解集 $\{2,3\}$。原题 $x=3$ 的唯一解是 $3$，$2$ 是因乘数 $x-2$ 为零使新等式两边同为零而添入的根。若限定允许集合为 $\mathbb R\setminus\{2\}$，此乘数在所有允许的数上非零；依据命题 2.1，乘法可以在该集合上反向除回，所以两方程同解，仍有唯一解 $3$。

</div>

<div data-mb-solution="equation-check-02-design-answer" data-mb-for="equation-check-02-design">

**2.5** 平方后 $x+C=(x-1)^2$，即 $x^2-3x+1-C=0$。指定候选 $5,-2$ 给出 $(x-5)(x+2)=x^2-3x-10$，于是 $1-C=-10$，得 $C=11$。根号限制 $x\ge-11$，两个候选均符合；但符号要求 $x-1\ge0$，只保留 $5$。原式代入 $\sqrt{5+11}=4=5-1$，所以唯一解为 $5$。可以追问：“$x=-2$ 时根号是否有定义，根号有定义是否就意味着左侧能等于 $-3$？”此时根号数值 $3$ 确实存在，但其非负值不可能等于右侧 $-3$。

</div>
