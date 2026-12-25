# 第三十三章　迭代终于会离开零点附近，为什么等待时间还能很长

在扩张固定点附近，离原点的距离每次大致乘一个大于一的常数，离开的时间通常只和初始距离的对数有关。若固定点导数恰为一，这条估算就失灵。迭代仍在往外走，却可能在零点附近停上很多步。下面选一个单调的局部模型，先用反迭代列出恰好还没走出去的所有初值，再从一个几乎线性变化的坐标中读出等待时间的幂次和常数。

## 33.1　反向切分出逃逸时间的层

在 $[0,\varepsilon]$ 上设 $T$ 连续且严格递增，$T(0)=0$，$T(x)>x$ 对 $x>0$ 成立。迭代只需定义到第一次离开小区间。记
$$
  \tau(x)=\min\{k\ge0:T^k(x)\ge\varepsilon\},\qquad
  a_0=\varepsilon,\quad a_{n+1}=T^{-1}(a_n).
\tag{33.1}
$$
原点取 $\tau(0)=\infty$。其余初值在逃逸前严格递增；若永不退出，其极限会是一个正的固定点，与假设矛盾。反迭代因单调性唯一，$a_n$ 递减趋零：若其极限为正，也会是局部固定点。对任意整数 $n\ge0$，准确的尾集合为
$$
                \{x:\tau(x)>n\}=[0,a_n).
\tag{33.2}
$$
恰位于 $a_n$ 的初值第 $n$ 步碰到边界，所以不属于这个开端点的尾集合。

## 33.2　用反幂坐标使每一步的变化有极限

假设对某个 $\beta,c>0$，当 $x\downarrow0$ 时
$$
                   T(x)=x+c x^{1+\beta}+o(x^{1+\beta}).
\tag{33.3}
$$

**定理 33.1（逃逸时间的精确幂次）。** 在这些假设下，
$$
           a_n\sim(\beta c n)^{-1/\beta},\qquad
           \tau(x)\sim\frac{x^{-\beta}}{\beta c}\quad(x\downarrow0).
\tag{33.4}
$$

**证明。** 由 $a_n=T(a_{n+1})$，用 (33.3) 得
$$
 a_{n+1}^{-\beta}-a_n^{-\beta}
 =a_{n+1}^{-\beta}
  \left[1-\left(1+c a_{n+1}^\beta+o(a_{n+1}^\beta)\right)^{-\beta}\right]
 \longrightarrow \beta c .
$$
把差分从开头累加，Cesàro 平均使 $a_n^{-\beta}/n\to\beta c$，证明第一式。若 $\tau(x)=n$，则 $a_n\le x<a_{n-1}$，故 $a_{n-1}^{-\beta}<x^{-\beta}\le a_n^{-\beta}$（边界处允许相应等号）。当 $x\downarrow0$，$n\to\infty$，两端除以 $n$ 都趋 $\beta c$，得到第二式。$\square$

例如可以选一个可精确求的模型：$T(x)=x(1-\beta c x^\beta)^{-1/\beta}$，只在 $0\le x\le\varepsilon<(\beta c)^{-1/\beta}$ 内使用。对正的初值，每一步使 $x^{-\beta}$ 减少 $\beta c$，所以逃逸步数就是 $(x^{-\beta}-\varepsilon^{-\beta})/(\beta c)$ 向上取整。这一模型把 (33.4) 中看见的常数直接做成精确式。

## 33.3　进入零点附近的分布会改变尾指数

若初始点 $X$ 的入射分布满足 $\mathbb P(0\le X<x)\sim C x^\theta$，其中 $\theta,C>0$，它在零点没有原子。由 (33.2) 和 (33.4)，
$$
                 \mathbb P(\tau(X)>n)
            \sim C(\beta c)^{-\theta/\beta}n^{-\theta/\beta}.
\tag{33.5}
$$
当入射密度在零处连续且正时，$\theta=1$，$C$ 就是零点密度。于是局部映射决定“给定初值等多久”，入射分布决定“长等待有多常见”，两部分不可混为一谈。由非负整数变量的尾和公式，平均等待有限当且仅当 $\theta>\beta$；更一般地，$q>0$ 阶矩有限当且仅当 $q<\theta/\beta$，由 $q\int_0^\infty t^{q-1}\mathbb P(\tau>t)\,dt$ 和幂尾比较得到。临界等号也发散。

这是一段局部动力的尾部计算。它没有假定全局映射一定把轨道重新投回这里，也没有由一次入射的分布直接推出全局不变测度。下一章会独立说明，若确实有一个保测度的回返系统，怎样把这样的回返尾放到稳态里理解。

## 习题

<div data-mb-exercise="ch33-ex01">

**33.1　精确反幂模型。** 取 $\beta=1,c=2,\varepsilon=1/8$，用 33.2 的精确模型求 $x=1/20$ 的逃逸时间，说明碰到边界那一步是否计入。

</div>

<div data-mb-exercise="ch33-ex02">

**33.2　密度通常，时间尾却不是指数。** 若 $T(x)=x+x^{3/2}$ 且入射密度在零处连续、取值二，求 $\mathbb P(\tau(X)>n)$ 的主项，判断均值与二阶矩。

</div>

<div data-mb-exercise="ch33-ex03">

**33.3　较少落在零点附近会带来什么？** 假设 $\theta=3\beta/2$，求尾指数，并判断一阶、$3/2$ 阶、二阶矩的敛散。

</div>

<div data-mb-exercise="ch33-ex04">

**33.4　原点上的原子不能并进连续尾。** 若初值以概率 $p\in(0,1)$ 等于零，其余分布满足 $\mathbb P(0<X<x\mid X>0)\sim Cx^\theta$，求 $\mathbb P(\tau>n)$ 的极限和趋向这极限的主项。

</div>

<div data-mb-exercise="ch33-ex05">

**33.5　局部高阶项为什么不改变主常数。** 若余项进一步满足 $T(x)=x+c x^{1+\beta}+O(x^{1+\beta+\eta})$，$\eta>0$，证明反幂差分的误差是 $O(a_{n+1}^{\min(\beta,\eta)})$，并解释为何不影响 (33.4) 的常数。

</div>

[查看本章题解](SOLUTIONS.md#第三十三章)
