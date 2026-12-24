# 第二十章　把核放在两点正中间，位置和频率怎样一起变换

一个函数可以集中在一小段位置，也可以集中在一小段频率，但只看其中一张图无法知道两种集中是否同步。Wigner 分布把二者放进同一张相空间图。它不一定是非负密度，优势却很具体：用核的中点定义 Weyl 算子之后，若对信号做线性剪切、缩放或 Fourier 变换，算子符号只需沿同一张相空间图换坐标。

## 20.1 中点核与一张双变量图

本章用一维位置 $x$ 与频率 $\xi$，内积对第一项线性，Fourier 算子采用酉归一化 $(\mathcal F f)(\xi)=(2\pi)^{-1/2}\int e^{-ix\xi}f(x)\,\mathrm dx$。对 Schwartz 符号 $a(x,\xi)$ 定义
$$
 (\operatorname{Op}^{w}(a)f)(x)
  =\frac1{2\pi}\iint e^{i(x-y)\xi}
       a\!\left(\frac{x+y}2,\xi\right)f(y)\,\mathrm dy\,\mathrm d\xi .
 \tag{20.1}
$$
中点 $(x+y)/2$ 区别于只在输出点取符号的左量子化。定义交叉 Wigner 函数
$$
 W(f,g)(q,\xi)=\int_{\mathbb R}e^{-iv\xi}
 f(q+v/2)\overline{g(q-v/2)}\,\mathrm dv .
 \tag{20.2}
$$

**命题 20.1（矩阵元、二次范数与边缘）。** 对 Schwartz 函数 $f,g$ 及符号 $a$，
$$
 \langle \operatorname{Op}^{w}(a)f,g\rangle
   =\frac1{2\pi}\iint a(q,\xi) W(f,g)(q,\xi)\,\mathrm dq\,\mathrm d\xi .
 \tag{20.3}
$$
又有
$$
 \begin{aligned}
 \|\operatorname{Op}^{w}(a)\|_{\mathrm{HS}}^2
    &=(2\pi)^{-1}\|a\|_{L^2(\mathbb R^2)}^2,\\
 \|W(f,g)\|_{L^2(\mathbb R^2)}^2&=2\pi\|f\|_2^2\|g\|_2^2,\\
 (2\pi)^{-1}\int W(f,g)(q,\xi)\,\mathrm d\xi&=f(q)\overline{g(q)},\\
 (2\pi)^{-1}\int W(f,g)(q,\xi)\,\mathrm dq
                  &=(\mathcal F f)(\xi)\overline{(\mathcal F g)(\xi)} .
 \end{aligned}
 \tag{20.4}
$$

**证明。** 在算子矩阵元中令 $q=(x+y)/2$、$v=y-x$；绝对雅可比为一，指数为 $e^{-iv\xi}$，于是 (20.3) 立即成立。平方可积核的 Hilbert–Schmidt 范数等于核的 $L^2$ 范数；用同一个中点和差变量，再对差变量与频率用 Plancherel，便得第一式。对 (20.2) 同样用 Plancherel、再还原两个位置，得第二式。对频率积分是 Fourier 反演在 $v=0$ 的值，得第三式；对位置积分令 $a_1=q+v/2$、$a_2=q-v/2$，两份积分分别是 $f,g$ 的 Fourier 变换，归一化给最后一式。$\square$

对 $g=f$，$W(f,f)$ 是实的，两个边缘也非负；但这不要求相空间图逐点非负。比如一个实奇函数在中点零处的乘积 $f(v/2)f(-v/2)$ 总为非正。取较多的相空间信息并不等于构造了一张普通联合概率表。

## 20.2 三种变换在相空间里的具体矩阵

考虑三个酉算子
$$
 (C_b f)(x)=e^{ibx^2/2}f(x),\qquad
 (V_s f)(x)=s^{-1/2}f(x/s)\quad(s>0),\qquad
 \mathcal F f.
$$
它们分别对应以下位置与频率的变换，其中向量按 $(x,\xi)$ 排列：
$$
 S_b=\begin{pmatrix}1&0\\b&1\end{pmatrix},\qquad
 D_s=\begin{pmatrix}s&0\\0&s^{-1}\end{pmatrix},\qquad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
 \tag{20.5}
$$

**定理 20.2（Wigner 协变与 Weyl 共轭）。** 若 $U$ 是其中任一个算子，$S$ 是对应矩阵，便有
$$
 W(Uf,Ug)=W(f,g)\circ S^{-1},\qquad
 U^*\operatorname{Op}^{w}(a)U=\operatorname{Op}^{w}(a\circ S).
 \tag{20.6}
$$
这个结论对有限个这样的算子的复合仍成立，矩阵按同样次序相乘。

**证明。** 对 $C_b$，(20.2) 里的相位差为 $e^{ibqv}$，所以输出为 $W(f,g)(q,\xi-bq)$。对 $V_s$，令 $v=su$，振幅的 $s^{-1}$ 与换元因子抵消，输出为 $W(f,g)(q/s,s\xi)$。对 $\mathcal F$，把两份 Fourier 积分先变成原位置的中点 $m$ 与差 $u$。固定 $q$ 时有
$$
 (\mathcal F f)(q+v/2)\overline{(\mathcal F g)(q-v/2)}
    =\frac1{2\pi}\int e^{-ivm}W(f,g)(m,q)\,\mathrm dm .
$$
这里 $W(f,g)(m,q)$ 是 Schwartz 函数，故再作 (20.2) 的 Fourier 积分，用反演得到 $W(f,g)(-\xi,q)$。这三式恰对应 (20.5) 的逆矩阵。

再将第一条关系代入 (20.3)，以 $S^{-1}(q,\xi)$ 为新变量。三矩阵的行列式都是一，故核中的符号换成 $a\circ S$；矩阵元对所有 Schwartz 测试函数相等，由有界延拓知算子相等。对复合重复该论证即得。$\square$

在二维相空间里，行列式为一的线性变换保住 $\mathrm dx\wedge\mathrm d\xi$，即保辛形式；这些可精确验证的对应是线性辛协变的例子。没有把任意非线性相空间变换也宣称为同样的精确规则。[下一章](21_oscillator_mehler_kernel_and_exact_egorov.md)将三种操作组合成简谐振子的旋转。

## 习题

<div data-mb-exercise="ch20-ex01">

**20.1　高斯的相空间图。** 对归一化 $h_0(x)=\pi^{-1/4}e^{-x^2/2}$，算出 $W(h_0,h_0)$，并用积分核对它的位置边缘。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2　两边非负，中间也能为负。** 对非零实奇 Schwartz 函数 $f$，证明 $W(f,f)(0,0)<0$，并写出两个非负边缘。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3　缩放与剪切交换后还一样吗。** 算出 $C_b V_s$ 与 $V_s C_b$ 对应的矩阵。给出两者相同的条件，并用函数上的公式核对。

</div>

<div data-mb-exercise="ch20-ex04">

**20.4　秩一核的 Weyl 符号。** 对 Schwartz 函数 $h,g$，令 $Tf=\langle f,g\rangle h$。从 (20.1) 对差变量作 Fourier 反演，求 $T$ 的 Weyl 符号，并核对 Hilbert–Schmidt 范数。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5　平移位置和调制频率。** 令 $U f(x)=e^{i\eta x}f(x-b)$，求 $W(Uf,Ug)$ 与 $U^*\operatorname{Op}^{w}(a)U$。此时相空间变化是线性还是仿射？

</div>
