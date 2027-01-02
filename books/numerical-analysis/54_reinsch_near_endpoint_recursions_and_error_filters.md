# 第五十四章　Reinsch 的端点递推与残差过滤

Clenshaw 递推在精确算术中成立，但端点附近第二类 Chebyshev 展开的中间量可能很大，最终输出需要对这些量作差。可直接将相邻中间变量的差引入递推，以改变端点附近的计算结构。本章介绍 Reinsch 改写，并精确推导两类局部计算残差在输出中的权重。

## 54.1 引入相邻临时量的差

使用 [上一章](53_clenshaw_evaluation_and_chebyshev_residuals.md) 的 $b_k$，令 $d_k=b_k-b_{k+1}$，从而得到适用于 $x$ 接近 $1$ 时的递推

$$
d_k=a_k+d_{k+1}+2(x-1)b_{k+1},\qquad
b_k=b_{k+1}+d_k,\qquad k=n,\ldots,1,
$$

以下设 $n\ge1$，初值 $d_{n+1}=b_{n+1}=b_{n+2}=0$；若 $n=0$ 则直接返回 $a_0$。输出为

$$
p(x)=a_0+(x-1)b_1+d_1.
$$

该关系由代数恒等变换得到：$2xb_{k+1}-b_{k+2}$ 拆成 $b_{k+1}+(b_{k+1}-b_{k+2})+2(x-1)b_{k+1}$。在精确算术里，两种递推对任意 $x$ 给出相同的多项式值。

在 $x=1$，递推简化为 $d_k=a_k+d_{k+1}$，输出即 $\sum a_j$。此时无须计算 $b_k$，可直接按从高次到低次的次序求和；若仍计算 $b_k$，溢出可能使无意义的 $0\cdot\infty$ 运算产生无效结果。

## 54.2 真正的差量在端点附近可以更小

由 $b_k=\sum_{j\ge k}a_jU_{j-k}$ 得

$$
d_k=\sum_{j=k}^n a_j(U_{j-k}(x)-U_{j-k-1}(x)).
$$

当 $x=\cos\theta$ 且 $0\le\theta<\pi$，用正弦差得

$$
U_l(x)-U_{l-1}(x)=\frac{\cos((2l+1)\theta/2)}{\cos(\theta/2)}.
$$

在 $0\le x\le1$ 时，分母至少为 $1/\sqrt2$，故

$$
|d_k|\le\sqrt2\sum_{j=k}^n |a_j|.
$$

与 $b_k$ 中含随次数增长的因子相比，差量的绝对界仅依赖系数绝对值之和。$b_k$ 仍然可能大，但它进入 $d_k$ 和输出时带上因子 $x-1$。该结构在接近右端点时有利，但并不能直接推出其他实数评价点的同等优势。

## 54.3 把两类残差分别记账

令实际计算值满足

$$
\begin{aligned}
\tilde d_k&=a_k+\tilde d_{k+1}+2(x-1)\tilde b_{k+1}+e_k,\\
\tilde b_k&=\tilde b_{k+1}+\tilde d_k+f_k,\\
\tilde p&=a_0+(x-1)\tilde b_1+\tilde d_1+e_0.
\end{aligned}
$$

初值仍精确为零，记 $f_{n+1}=0$。从第二行解出 $\tilde d_k=\tilde b_k-\tilde b_{k+1}-f_k$，代回第一行，得到上一章的普通 Clenshaw 递推形式，只是它的残差现在是 $e_k+f_k-f_{k+1}$。输出也变为 $a_0+x\tilde b_1-\tilde b_2+e_0-f_1$。用 53.2 的精确残差公式，再对 $f_k$ 的差分求和，得到

$$
\tilde p-p(x)
=\sum_{k=0}^n e_k T_k(x)
+\sum_{k=1}^n f_k\bigl(T_k(x)-T_{k-1}(x)\bigr).
$$

该恒等式不依赖任何随机误差假设；$e_k,f_k$ 可任意取值。$e_k$ 是计算差量时的残差，$f_k$ 来自将差量累加回较大的 $b_k$，两类残差在输出中的权函数不同。

## 54.4 右端点的差分抑制

对实数 $x\in[-1,1]$，写 $x=\cos\theta$，$0\le\theta\le\pi$，当 $1\le k\le n$ 时，

$$
|T_k(x)-T_{k-1}(x)|
=2|\sin((2k-1)\theta/2)\sin(\theta/2)|.
$$

由正弦模至多一，以及 $|\sin(mu)|\le m|\sin u|$ 对正整数 $m$ 成立（可用复指数幂差分解证明），分别得到

$$
|T_k(x)-T_{k-1}(x)|
\le\min\bigl(\sqrt{2(1-x)},(2k-1)(1-x)\bigr).
$$

若已得到局部残差的可靠非负上界 $|e_k|\le E_k,|f_k|\le F_k$，则 $|x|\le1$ 时输出误差至多

$$
\sum_{k=0}^n E_k+
\sum_{k=1}^n F_k\min\bigl(\sqrt{2(1-x)},(2k-1)(1-x)\bigr).
$$

在 $x=1$，第二类残差的输出系数完全为零；接近一时，它们对应的误差权重受到定量控制。要注意第一类残差仍以 $T_k(x)$ 为权重进入输出，因此不能仅由上述抑制性质得出较高相对精度的保证。如果评价点接近 $-1$，利用 $T_k(-x)=(-1)^kT_k(x)$，先对系数乘 $(-1)^k$，再在 $-x$ 接近一处用同一算法，便得到对应的左端处理。

## 54.5 习题

<div data-mb-exercise="ch54-ex01">

推导 Reinsch 差量递推及输出关系。对 $n=2$、任意实 $x$ 写出 $d_2,b_2,d_1,b_1$，并验证最终结果。

</div>

<div data-mb-exercise="ch54-ex02">

由 $U_l-U_{l-1}$ 的余弦公式得到 $|d_k|\le\sqrt2\sum_{j\ge k}|a_j|$ 对 $x\in[0,1]$ 成立。当 $x=1$、所有系数为正时，给出更精确的 $d_k$。

</div>

<div data-mb-exercise="ch54-ex03">

在 54.3 的误差模型中，假设只有一个 $f_j$ 非零，所有 $e_k$ 为零，写出输出误差。在 $x=1$ 与 $x=0$ 分别讨论其绝对值是否一定为零。

</div>

<div data-mb-exercise="ch54-ex04">

假设希望在 $x=1$ 计算一个 Chebyshev 多项式，普通反向递推可能有大的临时量。写出可直接执行的求值步骤，并说明它为何不能保证在系数正负严重相消时仍有相对精度。

</div>

<div data-mb-exercise="ch54-ex05">

若评价点是 $x=-1+\varepsilon$，其中 $0\le\varepsilon<1$，说明左端点的系数变号方法，并写出第二类残差 $f_k$ 对误差的相应权重上界。

</div>

[本章习题解答](SOLUTIONS.md#第五十四章)
