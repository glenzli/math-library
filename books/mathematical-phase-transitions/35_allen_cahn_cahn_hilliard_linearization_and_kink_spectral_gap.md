# 第三十五章　同一个双井能量，为什么守恒相场和非守恒相场长出不同图样

上一章的界面能告诉我们哪些静态构型比较便宜，但没有规定系统如何走向这些构型。如果序参量可以局部改变，系统甚至可以整块均匀地滚向一侧势阱；若总量必须守恒，则一处减少要在别处补回来，同样的能量梯度会产生另一种演化方程。在线性阶段，这个区别已经决定何种波长先增长。最后我们还要回到已经形成的一条双曲正切壁：除了整体平移这个无能耗方向外，其他线性变形究竟能多快地被压回去？这可以由同一个双井势导出的 Hessian 精确判断。

## 1　两种耗散守则

仍取 $W(u)=(1-u^2)^2/4$，把上一章的能量乘 $\varepsilon$，记
$$
 \mathcal E(u)=\int_0^L \bigl(\tfrac12\varepsilon^2|u_x|^2+W(u)\bigr)dx,\qquad
 \mu=-\varepsilon^2u_{xx}+W'(u).
$$
在周期区间内，对光滑解考虑两个归一化方程
$$
 \begin{array}{ll}
 \text{Allen--Cahn:}&u_t=-\mu,\\
 \text{Cahn--Hilliard:}&u_t=\partial_x^2\mu .
 \end{array}
 \tag{35.1}
$$

**命题 35.1（能量都下降，但只有一方保存总量）。** 两个方程分别满足
$$
 \frac{d}{dt}\mathcal E=-\int_0^L\mu^2\,dx,\qquad
 \frac{d}{dt}\mathcal E=-\int_0^L|\mu_x|^2\,dx .
 \tag{35.2}
$$
在第二方程中 $\int_0^L u\,dx$ 随时间保持不变，第一方程一般没有这个性质。

**证明。** 对能量微分，用周期分部积分得到 $\frac{d}{dt}\mathcal E=\int\mu u_t dx$；代 (35.1) 分别得两耗散式。对第二方程取空间积分，周期性使 $\int\mu_{xx}=0$；第一方程则给 $-\int W'(u)dx$，未必为零。$\square$

所以同一能量泛函并未唯一决定运动法则。这两个方程对应的耗散结构不同；在另一个模型中若动力学率选用别的归一化，下面的时间速率也要一起缩放。

## 2　常数状态的早期线性增长

在 Allen–Cahn 方程中，常数 $m$ 若要静止必须满足 $W'(m)=m^3-m=0$，即 $m\in\{-1,0,1\}$。Cahn–Hilliard 则把任意常数都变为零演化。用周期 Fourier 波数 $k_n=2\pi n/L$。

**定理 35.2（线性增长率与守恒带来的非零波长）。** 对各自的常数平衡，写 $u=m+v$，线性化后第 $n$ 个模的增长率分别是
$$
 \lambda_{\rm AC}(k_n)=-\varepsilon^2 k_n^2-W''(m),\qquad
 \lambda_{\rm CH}(k_n)=-k_n^2[\varepsilon^2 k_n^2+W''(m)].
 \tag{35.3}
$$
这里 $W''(m)=3m^2-1$。对 Cahn–Hilliard，若 $b=1-3m^2>0$，非零波数的增长带恰是 $0<k_n^2<b/\varepsilon^2$；连续波数下最快增长在 $|k|=\sqrt{b/(2\varepsilon^2)}$，率为 $b^2/(4\varepsilon^2)$。在周期有限区间，要选择 $k_n^2$ 与 $b/(2\varepsilon^2)$ 最近的允许非零值，且实际仍须处在增长带。Allen–Cahn 在 $m=0$ 时最快的模却是均匀模。

**证明。** 一阶化学势变分为 $-\varepsilon^2 v_{xx}+W''(m)v$。将 $v$ 的 Fourier 模代回两个方程，并用 $\partial_{xx} e^{ikx}=-k^2 e^{ikx}$，得到 (35.3)。若 $b>0$，第二增长率为 $b k^2-\varepsilon^2 k^4$，是关于 $k^2$ 的凹二次式，可写成 $b^2/(4\varepsilon^2)-\varepsilon^2(k^2-b/(2\varepsilon^2))^2$，故结论成立。零波数始终有 $\lambda_{\rm CH}(0)=0$，正是守恒总量；若固定质量，比较时直接排除零波数。若 $b\le0$，没有正增长模。第一种模型在 $m=0$ 的率为 $1-\varepsilon^2 k^2$，它从 $k=0$ 向外递减。$\square$

注意非平衡的均匀 Allen–Cahn 状态 $m\notin\{-1,0,1\}$ 本身要按 $\dot m=-W'(m)$ 演化；(35.3) 对它只给当前瞬间的线性系数，不能当成整个演化期的固定增长率。线性最快波数还不是晚期的最终畴宽，非线性竞争会改写后续图样。关于这两个不同耗散模型的背景可参看 [Allen–Cahn](https://doi.org/10.1016/0001-6160(79)90196-2) 与 [Cahn–Hilliard](https://doi.org/10.1063/1.1744102) 的原始工作。

## 3　一条已形成的壁：平移之外的精确线性谱隙

在整条实线上取 $q(x)=\tanh(x/(\sqrt2\varepsilon))$。它满足 $\varepsilon^2q''=W'(q)$，是静态 Allen–Cahn 连接层。对扰动 $v\in L^2(\mathbb R)$，其线性方程为 $v_t=-\mathscr L v$，其中
$$
 \mathscr L=-\varepsilon^2\partial_x^2+W''(q(x)).
$$
用等距坐标缩放 $y=x/(\sqrt2\varepsilon)$ 后，变为
$$
 2\mathscr L=-\partial_y^2+4-6\operatorname{sech}^2y
            =B_2^\ast B_2,\quad B_j=\partial_y+j\tanh y.
 \tag{35.4}
$$

**定理 35.3（平移核与可达的 $3/2$ 谱隙）。** $\ker\mathscr L$ 正好由 $q'(x)$ 张成。对 $v\perp q'$，有二次型下界 $\langle v,\mathscr L v\rangle\ge(3/2)\|v\|_2^2$，且常数可达。于是线性演化的非平移分量 $v_\perp$ 满足
$$
 \|v_\perp(t)\|_2\le e^{-3t/2}\|v_\perp(0)\|_2 .
 \tag{35.5}
$$

**证明。** 直接展开一阶因子得 (35.4)。零核即一阶方程 $B_2v=0$ 的平方可积解，是 $\operatorname{sech}^2y$ 的倍数，对应 $q'$。再算另一顺序的乘积，
$$
 B_2B_2^\ast=-\partial_y^2+4-2\operatorname{sech}^2y
            =B_1^\ast B_1+3\ge3I.
$$
所有算子的域取相应的 Sobolev 域，平方算子的势有界，故可用自伴谱定理。为严谨地把这个下界传到核的正交补，取 $h\in H^1$ 且 $h\perp\ker B_2$，置 $w=(B_2B_2^\ast)^{-1}B_2 h$，满足 $B_2(h-B_2^\ast w)=0$。另一方面 $h$ 与 $B_2^\ast w$ 均正交于核，故 $h=B_2^\ast w$。此时
$$
 \|B_2h\|^2=\|B_2B_2^\ast w\|^2\ge
 3\langle w,B_2B_2^\ast w\rangle=3\|h\|^2.
$$
回到 (35.4) 即得 $3/2$。而 $B_1\operatorname{sech}y=0$，所以 $B_2^\ast\operatorname{sech}y$ 是 $B_2^\ast B_2$ 的非零特征值 $3$ 对应的非零函数，达到下界。最后利用 $\mathscr L$ 的自伴性将线性解分解成零核投影及其正交补，再用谱下界对 $e^{-t\mathscr L}$ 估计即得 (35.5)。$\square$

界面平移不耗费势能；其余线性扰动有统一衰减。这个证明只给单个无限直线过渡层的线性结论，不能直接外推为多界面、周期边界或守恒方程下的任意非线性演化稳定。

## 4　习题

<div data-mb-exercise="ch35-ex01">

**35.1　周期波数刚好有并列最大值。** 令 $L=2\pi,\varepsilon=1/5,m=0$。分别列出 Cahn–Hilliard 的所有正增长 Fourier 波数和最快的模，再给 Allen–Cahn 的最快模，解释两种最大值不同的原因。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　均匀 Allen–Cahn 自己仍在演化。** 从 $0<m(0)<1/\sqrt3$ 的均匀初值出发，解 $\dot m=m(1-m^2)$，求它第一次达到 $1/\sqrt3$ 的时间。写出随这条均匀解扰动的 Fourier 模的线性方程，判断为何增长率不能一直保持初始值。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　两个常数平衡集合并不一样。** 给出一个能量严格下降且总量变化的 Allen–Cahn 均匀解例子，再比较同一均匀初值的 Cahn–Hilliard 解；从化学势和耗散式解释差异。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　直接作出谱隙等号的函数。** 在缩放坐标 $y$ 中计算 $B_2^\ast\operatorname{sech}y$、把它归一化，核对它正交于平移零模并满足 $\mathscr L$ 的对应本征值方程。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　为何有时观测到的是壁位置改变而不是形状改变。** 设线性初值 $v_0=\alpha q'+h$，$h\perp q'$。写出时间 $t$ 后的分解和误差上界；将它与 $q(x-d)$ 在小 $d$ 时的一阶展开比较，解释非零核分量的含义。

</div>
