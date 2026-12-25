# 第九十四章　单项式解析奇点的可积性临界值

多重次调和势出现对数奇点后，不仅可以研究它的曲率，还能考察它产生的权函数是否局部可积。以一个全纯函数的模长的负幂为权，当指数增大时，零点附近的积分最终可能发散。若奇点由一族单项式给出，把各半径改写成对数坐标，就可以把这个复杂的局部积分化成一个实多面体上的线性增长问题。本章给出精确的充要条件，包括临界点本身为何发散。

## 94.1　从复杂奇点到指数型积分

固定有限非空的指标集 $A\subset\mathbb Z_{\ge0}^n$，记 $z^\alpha=\prod_j z_j^{\alpha_j}$。考虑势与其权
$$
            \varphi_A(z)=\log\sum_{\alpha\in A}|z^\alpha|^2,
                 \qquad e^{-c\varphi_A(z)}
                       =\left(\sum_{\alpha\in A}|z^\alpha|^2\right)^{-c},
                       \qquad c\ge0.
\tag{94.1}
$$
在共同零点上势取 $-\infty$，当 $c>0$ 时权可取 $+\infty$；共同零点是零测集，积分可在其补集上计算。$c=0$ 时权定义为 $1$。这里的归一化直接用平方模的和；若改用对数模的另一种约定，指数参数需要相应换算。

势 $\varphi_A$ 是 psh：在共同零点之外，这是全纯向量模长平方的对数，其 Levi 形式沿任意复方向为
$$
      \frac{\|F\|^2\|\partial_v F\|^2-
                        |\langle\partial_v F,F\rangle|^2}{\|F\|^4}\ge0,
             \qquad F=(z^\alpha)_{\alpha\in A}.
$$
而 $\log(\|F\|^2+\epsilon)$ 也 psh（向量多加一个常数 $\sqrt\epsilon$），并随 $\epsilon\downarrow0$ 单调下降到 $\varphi_A$。下降极限上半连续，且圆盘次平均不等式在局部统一上界下由单调收敛延续，所以仍 psh；它不是整个域上恒 $-\infty$。

对 $\beta\in\mathbb Z_{\ge0}^n$，考察 $|z^\beta|^2e^{-c\varphi_A}$ 在原点附近的可积性，即是否在某个以原点为中心的小多圆盘内积分有限。取共同半径 $0<R<1$，写 $|z_j|^2=e^{-x_j}$，其中 $x_j>L=-2\log R>0$。极坐标每个因子的角积分为 $2\pi$，而 $r_j\,dr_j=-\frac12 e^{-x_j}\,dx_j$，故多圆盘上的原积分等于
$$
 \pi^n\int_{(L,\infty)^n}
              e^{-(\beta+\mathbf1)\cdot x}
                \Big(\sum_{\alpha\in A}e^{-\alpha\cdot x}\Big)^{-c}\,dx,
\tag{94.2}
$$
其中 $\mathbf1=(1,\ldots,1)$。

记 $m_A(x)=\min_{\alpha\in A}\alpha\cdot x$。由于
$$
          e^{-m_A(x)}\le\sum_{\alpha\in A}e^{-\alpha\cdot x}
                            \le |A|e^{-m_A(x)},
$$
(94.2) 的可积性等价于
$$
       \int_{(L,\infty)^n}e^{-H(x)}\,dx<\infty,\qquad
                   H(x)=(\beta+\mathbf1)\cdot x-cm_A(x).
\tag{94.3}
$$
这里 $H$ 连续、正齐次（对于非负实数缩放），且为有限个线性函数的逐点最大值。因此它在整个实空间上 Lipschitz。

## 94.2　每一条非负射线都必须具有严格衰减

**定理 94.1。** $|z^\beta|^2e^{-c\varphi_A}$ 在原点附近局部可积，当且仅当
$$
              (\beta+\mathbf1)\cdot x>c\,m_A(x)
       \qquad\text{对所有 }x\in\mathbb R_{\ge0}^n\setminus\{0\}.
\tag{94.4}
$$

**证明。** 若所有方向上都有严格不等式，则在紧单纯形 $\{x\ge0:\sum_jx_j=1\}$ 上，$H$ 的连续最小值 $\delta$ 严格正。由正齐次性，$H(x)\ge\delta\sum_j x_j$ 对所有 $x\ge0$ 成立。因此 (94.3) 被一个可积的乘积指数函数控制，积分有限。

反之，若存在 $u\ge0$、$u\ne0$ 使 $H(u)\le0$，则 (94.3) 在任何 $L>0$ 下都发散。为处理 $u$ 可能位于正正交锥的边界，取平移向量 $b=(L+2)\mathbf1$，取固定小球半径 $d\in(0,1)$，并选 $t_k=kT$，其中 $T\|u\|>2d$。球 $B(b+t_k u,d)$ 全部在 $(L,\infty)^n$ 内且彼此不交。由 Lipschitz 界和正齐次性，每个这样的球上
$$
       H(x)\le H(t_ku)+C\|x-t_ku\|
             \le t_kH(u)+C(\|b\|+d)\le C(\|b\|+d).
$$
所以每个球对于 (94.3) 的积分至少为同一个正常数，即使 $H(u)=0$ 也如此。对无穷多个不交球求和即得发散。证毕。

## 94.3　局部可积性阈值及例子

将 (94.4) 用于 $\beta=0$，定义复奇异指数
$$
     c_0(\varphi_A)=\sup\{c\ge0:\ e^{-c\varphi_A}
                                       \text{ 在原点附近可积}\}.
$$
假设 $0\notin A$，令 $M=\max_{x\ge0,\ \sum x_j=1}m_A(x)$。$M$ 存在；且 $x=\mathbf1/n$ 时所有非零 $\alpha$ 的内积至少 $1/n$，故 $M>0$。定理说明在 $0\le c<c_0$ 时恰好可积，其中
$$
                        c_0(\varphi_A)=1/M.
\tag{94.5}
$$
在 $c=c_0$ 时，达到 $M$ 的方向使 (94.4) 等号成立，故临界值本身不可积。若 $0\in A$，势在原点附近有界，所有有限 $c$ 都可积，故阈值为 $+\infty$。

例如 $A=\{(a,0),(0,b)\}$，正整数 $a,b$。有 $m_A(x,y)=\min(ax,by)$。对 $x,y\ge0$，
$$
              x+y\ge (1/a+1/b)m_A(x,y),
$$
取 $(x,y)=(1/a,1/b)$ 时等号成立。故 $c_0=1/a+1/b$。更一般地，若给被积函数乘上 $|z_1^p z_2^q|^2$，由 $(p+1)x+(q+1)y\ge[(p+1)/a+(q+1)/b]m_A(x,y)$，又在同一方向取等，可积的充要条件变成
$$
                          c<\frac{p+1}{a}+\frac{q+1}{b}.
\tag{94.6}
$$
若 $m_A(x,y)=0$ 且方向非零，左侧本来严格正，故并不会产生额外限制。这些临界值都来自可明确指出的一条最慢衰减方向，而不是径向试算所得的单向估计。

## 习题

<div data-mb-exercise="ch94-ex01">

**练习 94.1。** 若 $A=\{\alpha\}$ 只有一个指标，证明可积性的条件等价于每个 $j$ 都满足 $\beta_j+1>c\alpha_j$。用一元积分分别验证每一个边界指数。

</div>

<div data-mb-exercise="ch94-ex02">

**练习 94.2。** 设 $A=\{a_je_j:1\le j\le n\}$，其中 $a_j$ 为正整数、$e_j$ 为标准坐标向量。求 $|z^\beta|^2e^{-c\varphi_A}$ 可积的充要条件及 $\beta=0$ 时的临界值。

</div>

<div data-mb-exercise="ch94-ex03">

**练习 94.3。** 对 $A=\{(2,0),(1,1),(0,3)\}$，用单纯形公式 (94.5) 求 $c_0$。特别注意新加入的交叉单项式是否改变临界值。

</div>

<div data-mb-exercise="ch94-ex04">

**练习 94.4。** 对权 $(|z_1|^2|z_2|^2)^{-c}$，解释为什么只考察对角方向 $x_1=x_2$ 在一般带分子单项式的情形不够。以分子 $|z_2|^4$ 构造一个对角方向给严格衰减、但实际仍不可积的 $c$。

</div>

<div data-mb-exercise="ch94-ex05">

**练习 94.5。** 设 $A\subset A'$ 均为有限非空指标集，证明 $c_0(\varphi_A)\le c_0(\varphi_{A'})$，并用 (94.5) 再验证此序关系，包括 $0\in A'$ 的情况。

</div>

[本章习题解答](SOLUTIONS.md#第九十四章)
