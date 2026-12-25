# 第一百零一章　多元公约数的极限分布：把同一素数的最小与最大分开

三项中有两项为偶数，不足以让最大公约数为偶数，却已经足以让最小公倍数为偶数。把同一个素数在各项中的指数排在一起，最大公约数取最小值，最小公倍数取最大值；两个统计对象自然不能当成独立。与此同时，有限多个不同素数的要求仍可用中国剩余定理分开。要分清这两件事，先从多元互素的计数开始。

## 101.1 多元互素计数与固定公约数

令整数 $k\ge2$，定义 $C_k(N)$ 是 $1\le a_i\le N$（$1\le i\le k$）中满足 $\gcd(a_1,\ldots,a_k)=1$ 的有序组个数，$N$ 为正整数。把互素指示写为 $\sum_{d\mid\gcd(a_1,\ldots,a_k)}\mu(d)$，逐个公共除数计数，得
$$
 C_k(N)=\sum_{d\le N}\mu(d)\left\lfloor\frac Nd\right\rfloor^k.
 \tag{101.1}
$$
对固定 $d$，除以 $N^k$ 后各项趋于 $\mu(d)/d^k$，且所有项绝对值均被 $d^{-k}$ 控制。因此按有限截断和统一尾项取极限，有 $C_k(N)/N^k\to 1/\zeta(k)$。倒数级数与 (98.2) 中所证明的恒等式相同。

还可量化这个误差。对 $x\ge1$，由平均值定理及 $x-\lfloor x\rfloor<1$，
$$
 0\le x^k-\lfloor x\rfloor^k\le kx^{k-1}.
$$
对 $d\le N$ 求和，取整误差为 $O_k(N^{k-1}\sum_{d\le N}d^{1-k})$。将主项的和扩至无穷，另添至多 $N^k\sum_{d>N}d^{-k}\le N/(k-1)$ 的误差，故
$$
 C_k(N)=\frac{N^k}{\zeta(k)}
 +\begin{cases}
 O(N\log(2N)),&k=2,\\
 O_k(N^{k-1}),&k\ge3.
 \end{cases}
 \tag{101.2}
$$

若 $A_1,\ldots,A_k$ 独立均匀取自 $\{1,\ldots,N\}$，记 $G_N=\gcd(A_1,\ldots,A_k)$。对固定正整数 $g$，事件 $G_N=g$ 由 $A_i=g u_i$ 且 $u_i$ 多元互素刻画，所以
$$
 \mathbb P(G_N=g)=\frac{C_k(\lfloor N/g\rfloor)}{N^k}
 \longrightarrow\frac{1}{\zeta(k)g^k},
 \tag{101.3}
$$
其中含 $C_k(0)=0$ 的约定。极限的各项对 $g$ 求和等于一，因为分母中恰有归一化因子 $\zeta(k)$。这个参数 $k$ 决定公约数分布尾部的衰减速度。

## 101.2 一个素数的两个端点

记 $L_N=\operatorname{lcm}(A_1,\ldots,A_k)$。对一固定素数 $p$，正整数 $n$ 的赋值 $v_p(n)$ 是使 $p^e\mid n$ 的最大非负整数 $e$；定义
$$
 U_{p,N}=v_p(G_N)=\min_i v_p(A_i),\qquad
 V_{p,N}=v_p(L_N)=\max_i v_p(A_i).
$$
上述等式逐素数由最大公约数和最小公倍数的定义得到。对整数 $0\le a\le b$，事件 $U_{p,N}\ge a,\ V_{p,N}\le b$ 要求每个输入的 $p$ 指数都在 $[a,b]$。单个输入必须是 $p^a$ 的倍数而非 $p^{b+1}$ 的倍数，因此
$$
 \mathbb P(U_{p,N}\ge a,\ V_{p,N}\le b)
 =\left(\frac{\lfloor N/p^a\rfloor-\lfloor N/p^{b+1}\rfloor}{N}\right)^k
 \longrightarrow (p^{-a}-p^{-b-1})^k.
 \tag{101.4}
$$
若 $a>b$，事件为空，因为最小值不大于最大值。各自的边际极限则为
$$
 \mathbb P(U_{p,N}\ge a)\longrightarrow p^{-ak},\qquad
 \mathbb P(V_{p,N}\le b)\longrightarrow (1-p^{-b-1})^k
 \quad(a,b\ge0).
$$
两者不独立，例如 $U_{p,N}\ge1$、$V_{p,N}\le0$ 的交集总为空，各边际极限却均为正。

## 101.3 不同素数的有限检查可以相乘

**定理 101.1（有限素数的局部联合极限）。** 设 $F$ 是有限素数集，对各 $p\in F$ 给出整数 $0\le a_p\le b_p$。则
$$
 \mathbb P\bigl(U_{p,N}\ge a_p,\ V_{p,N}\le b_p\text{ 对所有 }p\in F\bigr)
 \longrightarrow \prod_{p\in F}(p^{-a_p}-p^{-b_p-1})^k .
 \tag{101.5}
$$

**证明。** 对一个输入，固定素数 $p$ 的要求是它落在模 $p^{b_p+1}$ 的 $p^{b_p+1-a_p}-1$ 个允许剩余类中：先挑出所有 $p^{a_p}$ 的倍数类，再排除零类。不同素数的模数两两互素，中国剩余定理将允许类的数目相乘。于是单输入在模 $\prod_{p\in F}p^{b_p+1}$ 下的允许比例是 $\prod_{p\in F}(p^{-a_p}-p^{-b_p-1})$。作为固定模数下的周期条件，它在前 $N$ 个整数的比例趋于同一值。$k$ 个输入独立取样，故对该比例取 $k$ 次幂，得到 (101.5)。若 $F$ 为空，所有条件皆无，空积与概率同为一。证毕。

例如 $k=2$，同时要求两个输入的二指数都恰为一、三指数都至多为一。这对应 $[a_2,b_2]=[1,1]$、$[a_3,b_3]=[0,1]$，极限为 $[(1/2-1/4)(1-1/9)]^2=4/81$。对单个输入也可以模三十六计数：模四余二只有一类，模九非零有八类，故允许比例 $8/36=2/9$。有限素数的这种乘法并不直接允许无限相乘；若要同时排除任意大的素数，还需给大素数造成的误计单独找界。

## 习题

<div data-mb-exercise="ch101-ex01">

固定 $k=3,g=2$，求 $\mathbb P(G_N=2)$ 的极限，并由 (101.2) 证明其与极限的差为 $O(1/N)$。

</div>

<div data-mb-exercise="ch101-ex02">

设 $t\in\mathbb R$。证明当 $t<k-1$ 时，$\mathbb E(G_N^t)\to\zeta(k-t)/\zeta(k)$；当 $t\ge k-1$ 时，证明该期望趋于正无穷。后一结论不要求给出发散速度。

</div>

<div data-mb-exercise="ch101-ex03">

取 $k=3,p=2$。求 $U_{2,N}\ge1$ 且 $V_{2,N}\le2$ 的极限概率；再求已知三个输入全为偶数的条件下，$V_{2,N}\le2$ 的极限概率。要求用模八的允许类解释两个答案。

</div>

<div data-mb-exercise="ch101-ex04">

取 $k=2$。求 $U_{2,N}=1$ 且 $V_{3,N}=0$ 的极限概率。可直接数模十二的允许类，也可在模四、模三的有限极限之间作差；说明为何两种计数一致。

</div>

<div data-mb-exercise="ch101-ex05">

对整数 $0\le a<b$，用 (101.4) 的四项差给出 $\mathbb P(U_{p,N}=a,V_{p,N}=b)$ 的极限。另处理 $a=b$ 的情形，并算出 $p=2,k=2,a=0,b=1$ 的具体值。

</div>
