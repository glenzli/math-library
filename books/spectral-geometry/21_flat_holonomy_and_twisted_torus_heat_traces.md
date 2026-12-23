# 第二十一章　局部相位都能消去，振动为何仍能辨认绕行

在一圈导线上，假如每一小段都可以重新选相位，把一个附加项消掉，走完一圈后是否还能用同一个相位？答案由绕行后积累的角度决定：若不是整周，就不能把这些局部选择粘成一个全局函数。平直环面给了一个能精确计算的例子。原来的 Fourier 频率格点只是被平移了一点，但热扩散还可以从另一端看：每个绕行圈数都带着自己的相位，不绕行的最短距离部分却一点没变。

## 21.1　局部换相位与全局允许的规范

令 $\Lambda\subset\mathbb R^d$ 是满秩格，平直环面 $T=\mathbb R^d/\Lambda$ 的体积记为 $V$，对偶格为
$$
\Lambda^*=\{\mu\in\mathbb R^d:\langle\mu,\ell\rangle\in\mathbb Z\ \text{对所有 }\ell\in\Lambda\}.
$$
固定向量 $\alpha\in\mathbb R^d$，以 $A=\alpha\cdot dx$ 记环面上的常系数实一形式。在复值函数上令 $\nabla^A=d-iA$，磁 Laplace 算子取非负号 $\Delta_A=(\nabla^A)^*\nabla^A$。「磁」在这里表示导数带相位联络；此例 $dA=0$，并没有局部曲率。绕方向 $\ell$ 的闭路上，平行方程 $\nabla^A u=0$ 给相位乘子 $e^{i\langle\alpha,\ell\rangle}$，这批乘子称为平坦联络的**绕行相位**（holonomy）。

如果 $g=e^{i\phi}$ 是可用的相位函数，令 $A'=A+d\phi$，则
$$
(d-iA')(g u)=g(d-iA)u .
\tag{21.1}
$$
在覆盖空间可取 $\phi(x)=-\alpha\cdot x$ 消去 $A$，但 $g$ 只有在 $\alpha\in2\pi\Lambda^*$ 时才是环面的单值函数。更一般地，两个常系数联络因这种逐点乘相位而等价，当且仅当它们的向量差在 $2\pi\Lambda^*$ 中。一方面，由绕行一周后乘子的比值得必要性；另一方面若差是 $2\pi\mu$，可直接使用 $e^{2\pi i\langle\mu,x\rangle}$。这里允许角度函数 $\phi$ 本身只在局部单值，真正需要全局单值的是 $g$。所以「$A$ 作为实形式恰当」比「可以用圆值相位消去 $A$」更强。

## 21.2　Fourier 格点平移后，最近点决定基态

**定理 21.1（常联络的环面谱）。** 复 $L^2(T)$ 的标准 Fourier 基
$$
\varphi_\mu(x)=V^{-1/2}e^{2\pi i\langle\mu,x\rangle},\qquad \mu\in\Lambda^*,
$$
是 $\Delta_A$ 的一组本征基，对应值为
$$
\lambda_\mu(\alpha)=|2\pi\mu-\alpha|^2.
\tag{21.2}
$$
因此最低本征值是 $\alpha$ 到 $2\pi\Lambda^*$ 的距离平方，复重数为达到最近距离的格点数。

**证明。** Fourier 基的完备性是第九章的普通平直环面分解。每个方向的联络导数作用在 $\varphi_\mu$ 上只乘 $i(2\pi\mu-\alpha)_j$；非负型 $\int_T|\nabla^A u|^2$ 因而在这组正交基上对角，给（21.2）。格点离开任何有界球时距离趋无穷，所以最近点存在且有限。$\square$

**例 21.1。** 长为 $L$ 的圆将绕行角记为 $\theta=\alpha L$，则 $\lambda_m=(2\pi m-\theta)^2/L^2$。若 $\theta$ 从 $0$ 增到 $2\pi$，最低值先由 $m=0$ 给出，再由 $m=1$ 给出；在 $\theta=\pi$，两支恰好相等。只有在 $\theta$ 是整周时出现零模。把 $\alpha$ 换成 $-\alpha$ 也不改谱，因为可将 $\mu$ 换成 $-\mu$，但这两联络通常不是逐点乘相位等价；「谱相同」不能机械替换成「绕行相位相同」。

## 21.3　热核的一种写法看频率，另一种写法看绕路

记 $z=x-y$ 在 $\mathbb R^d$ 中任选一个提升，$t>0$，以及欧氏热核
$h_t(z)=(4\pi t)^{-d/2}\exp(-|z|^2/(4t))$。

**定理 21.2（按绕行的热核与热迹）。** 环面的磁热核可写成
$$
\begin{aligned}
K_A(t;x,y)
&=\frac1V\sum_{\mu\in\Lambda^*}e^{-t|2\pi\mu-\alpha|^2}e^{2\pi i\langle\mu,z\rangle}\\
&=\sum_{\ell\in\Lambda}h_t(z+\ell)e^{i\langle\alpha,z+\ell\rangle}.
\end{aligned}
\tag{21.3}
$$
其热迹为
$$
H_A(t)=\frac{V}{(4\pi t)^{d/2}}
\sum_{\ell\in\Lambda}e^{-|\ell|^2/(4t)}\cos\langle\alpha,\ell\rangle.
\tag{21.4}
$$
若绕行相位非平凡，则 $H_A(t)<H_0(t)$ 对所有 $t>0$ 成立；而 $t\downarrow0$ 时两者差比任意固定正幂的 $t$ 还小。

**证明。** 第一式来自定理 21.1 的谱展开。第二式是将函数 $z\mapsto h_t(z)e^{i\langle\alpha,z\rangle}$ 沿格周期化。高斯衰减使两和式对固定 $t>0$、$z$ 在基本域内绝对一致收敛。对第二式求第 $\mu$ 个 Fourier 系数，可将基本域的平移部分拼起来，得到
$$
\frac1V\int_{\mathbb R^d}h_t(z)e^{-i\langle2\pi\mu-\alpha,z\rangle}\,dz
=\frac1V e^{-t|2\pi\mu-\alpha|^2}.
$$
这里用了欧氏高斯积分，与第九章无联络时的计算相同，只把频率平移。系数与第一式相同，便得（21.3）。取 $z=0$ 并积过整个环面，用 $\ell$ 与 $-\ell$ 抵消虚部，得到（21.4）。

两热迹相减后，$\ell=0$ 项消去，而每个剩余绕行项都有非负因子 $1-\cos\langle\alpha,\ell\rangle$。若相位非平凡，有一项严格为正，所以对所有正时间有严格差。若 $L_{\min}$ 是非零格向量的最小长度，则对 $0<t\le1$，
$$
\sum_{\ell\ne0}e^{-|\ell|^2/(4t)}
\le e^{-L_{\min}^2/(8t)}
\sum_{\ell\ne0}e^{-|\ell|^2/8}.
$$
最后一个和有限，故热迹差为 $O(t^{-d/2}e^{-L_{\min}^2/(8t)})$，证得小于任意幂。$\square$

所以局部短时系数可以完全相同，整条热迹却不相同。这里发现的差异来自需要绕一圈才能读出的几何，而不是把局部扩散速度改了。

## 21.4　习题

<div data-mb-exercise="ch21-ex01">

**1.** 取长为 $L$ 的圆，写出最低本征值随绕行角 $\theta\in\mathbb R$ 的公式。判定最低值的重数何时为二、何时为一，以及何时为零本征值。

</div>

<div data-mb-exercise="ch21-ex02">

**2.** 矩形环面两边长为 $L_1,L_2$，相应绕行角为 $\pi,\pi/2$。求最低本征值与重数。若将第二个绕行角减去 $2\pi$，说明怎样在 Fourier 指标上看出整个谱不变。

</div>

<div data-mb-exercise="ch21-ex03">

**3.** 令平面格由 $(1,0),(1/2,1)$ 生成，取 $\alpha=(\pi,-\pi/2)$。写出对偶格的一组基，算出最低本征值与重数；说明为什么不能逐个直角坐标任取最近整数来代替对偶格问题。

</div>

<div data-mb-exercise="ch21-ex04">

**4.** 长为 $L$ 的圆上令 $A=f(x)\,dx$，其中 $f$ 光滑且周期。构造一个周期实相位，把它与常系数联络等价，并给出该 $A$ 的一组归一化本征函数。

</div>

<div data-mb-exercise="ch21-ex05">

**5.** 在圆上若 $\theta\notin2\pi\mathbb Z$，从绕行和式读出 $t\downarrow0$ 时 $H_0(t)-H_A(t)$ 的首个非零绕行项，并给出从其余绕行来的余项上界。

</div>

[本章习题解答](SOLUTIONS.md#第二十一章)
