# 第三十五章　开普勒反函数的傅里叶系数为什么恰好是 Bessel 函数

第四章给出平近点角与偏近点角之间的换元。椭圆偏心率越大，均匀增加的平近点角与偏近点角就越不像彼此。若把它们的差看成周期函数，全部傅里叶系数能通过一个振荡积分显式求出；同一个积分还能解释当偏心率逼近一时，指数衰减的估计为何失效。本章只研究这一经典反函数的解析结构。

## 35.1 先把反函数减去线性部分

沿用第四章的记号，令 $0\le e<1$，$\Phi_e(\chi)=\chi-e\sin\chi$。因为 $\Phi_e'(\chi)=1-e\cos\chi\ge1-e>0$ 且 $\Phi_e(\chi)-\chi$ 有界，$\Phi_e:\mathbb R\to\mathbb R$ 是严格递增的光滑双射。定义

$$
 \chi_e(\ell)=\Phi_e^{-1}(\ell),\qquad h_e(\ell)=\chi_e(\ell)-\ell .
$$

由 $\Phi_e(\chi+2\pi)=\Phi_e(\chi)+2\pi$ 和奇对称性，$h_e$ 是周期为 $2\pi$ 的光滑奇函数。对每个整数 $m$，实变量 $z$，第一类整数阶 Bessel 函数采用积分定义

$$
 J_m(z)=\frac1{2\pi}\int_{-\pi}^{\pi}
             \exp(i(m x-z\sin x))\,dx
       =\frac1\pi\int_0^\pi\cos(m x-z\sin x)\,dx.
 \tag{35.1}
$$

第二式利用了相位的奇性，虚部积分为零。约定 $n=1,2,\ldots$。

**定理 35.1（反函数的 Fourier–Bessel 展开）。** 对每个 $e\in[0,1)$，在全体实数上一致有

$$
 \chi_e(\ell)=\ell+2\sum_{n=1}^\infty
                  \frac{J_n(ne)}n\sin(n\ell).
 \tag{35.2}
$$

级数可逐项作任意有限阶微分。

**证明。** $h_e$ 的余弦与常数系数为零。设 $b_n$ 是其正弦系数。分部积分时 $h_e(\pi)=h_e(-\pi)=0$，并由逆函数换元，

$$
 \begin{aligned}
 b_n&=\frac1\pi\int_{-\pi}^\pi h_e(\ell)\sin(n\ell)\,d\ell\\
 &=\frac1{\pi n}\int_{-\pi}^\pi
             (\chi_e'(\ell)-1)\cos(n\ell)\,d\ell\\
 &=\frac1{\pi n}\int_{-\pi}^\pi
             \cos(n(\chi-e\sin\chi))\,d\chi
   =\frac{2J_n(ne)}n .
 \end{aligned}
$$

其中 $\int_{-\pi}^{\pi}\cos(n\ell)d\ell=0$，而 $\chi_e(\pm\pi)=\pm\pi$。对固定 $e<1$，光滑周期函数任意多次分部积分均无边界项，故每个整数 $k\ge1$ 有 $|b_n|\le C_{e,k}/n^k$；这给出绝对一致收敛与逐项求导。由三角系统在 $L^2$ 中的完备性，其和与 $h_e$ 相等；两者连续使等式逐点成立。证毕。

## 35.2 余弦与正弦也能作同一个换元

有两个简便的相邻阶关系。对 $z\in\mathbb R$，

$$
 J_n'(z)=\frac{J_{n-1}(z)-J_{n+1}(z)}2,\qquad
 nJ_n(z)=\frac z2(J_{n-1}(z)+J_{n+1}(z)).
 \tag{35.3}
$$

前式由 (35.1) 对 $z$ 求导，再用 $\sin x\sin A=[\cos(A-x)-\cos(A+x)]/2$。后式将 $\frac{d}{dx}\sin(nx-z\sin x)$ 在 $[0,\pi]$ 积分，利用端点值零，展开 $\cos x\cos A$ 得到。特别地，后一式不是在 $z=0$ 处除以 $z$ 的公式。

**命题 35.2（两个周期函数的展开）。** 对 $0<e<1$，

$$
 \begin{aligned}
 \cos\chi_e(\ell)
 &=-\frac e2+2\sum_{n\ge1}
             \frac{J_n'(ne)}n\cos(n\ell),\\
 \sin\chi_e(\ell)
 &=2\sum_{n\ge1}
             \frac{J_n(ne)}{ne}\sin(n\ell).
 \end{aligned}
 \tag{35.4}
$$

**证明。** 常数项按 $d\ell=(1-e\cos\chi)d\chi$ 平均，余弦均值 $-e/2$，正弦均值 $0$。利用奇偶性只须计算两类非零系数。对余弦作分部积分，系数为

$$
 \frac1{\pi n}\int_{-\pi}^\pi
       \sin\chi\sin(n\chi-ne\sin\chi)\,d\chi
   =\frac{J_{n-1}(ne)-J_{n+1}(ne)}n.
$$

对正弦作分部积分则为

$$
 \frac1{\pi n}\int_{-\pi}^{\pi}
       \cos\chi\cos(n\chi-ne\sin\chi)\,d\chi
 =\frac{J_{n-1}(ne)+J_{n+1}(ne)}n .
$$

用 (35.3) 化简即可。与定理 35.1 相同，光滑性给出一致收敛。$e=0$ 时直接由 $\chi_0=\ell$ 得到余弦和正弦，无须使用 $e$ 作分母。证毕。

**例题 35.3（从二次平均读出无穷和）。** 记 $\langle f\rangle=(2\pi)^{-1}\int_{-\pi}^{\pi}f(\ell)d\ell$。按偏近点角换元得 $\langle\cos^2\chi_e\rangle=\langle\sin^2\chi_e\rangle=1/2$。由 Parseval 等式和 (35.4)，

$$
 \sum_{n\ge1}\frac{J_n'(ne)^2}{n^2}
      =\frac14-\frac{e^2}{8},\qquad
 \sum_{n\ge1}\frac{J_n(ne)^2}{n^2}=\frac{e^2}4.
 \tag{35.5}
$$

这里常数项不能从余弦平方平均中遗漏。正弦无额外常数项，第二个和也可从 $h_e=e\sin\chi_e$ 直接推出。

## 35.3 指数衰减从复积分的哪一步产生

**定理 35.4（固定偏心率的指数上界）。** 对 $0<e<1$，令

$$
 \eta_e=\operatorname{arcosh}(1/e),\qquad
 D(e)=\eta_e-\sqrt{1-e^2}>0 .
$$

则 $|J_n(ne)|\le \exp(-nD(e))$，且取 (35.2) 的前 $N\ge0$ 项，反函数的一致余项满足

$$
 \left|h_e(\ell)-2\sum_{n=1}^N
          \frac{J_n(ne)}n\sin(n\ell)\right|
 \le \frac{2\exp(-(N+1)D(e))}
              {(N+1)(1-\exp(-D(e)))}.
 \tag{35.6}
$$

**证明。** (35.1) 的指数被积函数全纯且因为 $n$ 为整数而周期为 $2\pi$。用矩形围道把积分路径从 $[-\pi,\pi]$ 上移到 $[-\pi+i\eta,\pi+i\eta]$，竖边抵消。对实 $x$、$\eta\ge0$，被积函数的绝对值为

$$
 \exp(-n(\eta-e\cos x\sinh\eta))
 \le \exp(-n(\eta-e\sinh\eta)).
$$

最大化 $\eta-e\sinh\eta$；其导数 $1-e\cosh\eta$ 先正后负，在 $\eta_e$ 处为零，第二项 $e\sinh\eta_e=\sqrt{1-e^2}$。最大值严格为正，因为零点 $\eta=0$ 值为零且其导数为 $1-e>0$。最后对尾项用 $1/n\le1/(N+1)$ 及几何级数求和。证毕。

这个证明显式给出上界，不是声称每一项都等于该指数，也没有把 $e$ 取到一。更精确地，

$$
 D(e)=\int_e^1\frac{\sqrt{1-u^2}}u\,du
     \sim\frac{2\sqrt2}3(1-e)^{3/2}
         \quad(e\uparrow1).
 \tag{35.7}
$$

求导得 $D'(e)=-\sqrt{1-e^2}/e$，再用 $D(1-)=0$；被积函数在 $u\uparrow1$ 时与 $\sqrt{2(1-u)}$ 等价，相应积分的比值趋于一。这说明固定偏心率的指数控制并非一致于全部 $e\in[0,1)$。下一章在同一个振荡积分上研究这一端点。

参考：[NIST DLMF §10.9(i) Bessel 函数积分表示](https://dlmf.nist.gov/10.9)。

## 习题

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 证明 $\chi_e(2\pi-\ell)=2\pi-\chi_e(\ell)$；求 $h_e$ 的最大绝对值以及所有达到该值的 $\ell$（先假定 $0<e<1$）。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 从 (35.1) 直接求 $J_n(0)$、$J_n'(0)$（$n\ge1$）；利用它们检验 (35.4) 在 $e\downarrow0$ 时逐个系数的极限。

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 由逆函数导数和 Parseval 证明
$\sum_{n\ge1} J_n(ne)^2=\frac12((1-e^2)^{-1/2}-1)$，$0\le e<1$。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 固定 $e=3/5$，精确求 $\eta_e,D(e)$；用 (35.6) 写出前十项后一致余项的显式上界。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 令 $\delta=1-e$。在固定实 $\lambda>0$ 且 $N_\delta=\lfloor\lambda\delta^{-3/2}\rfloor$ 时，求 $\exp(-N_\delta D(e))$ 的极限，并给出 (35.6) 右侧的极限。解释它为什么不保证任意小的误差，除非另行增大 $\lambda$。

</div>
