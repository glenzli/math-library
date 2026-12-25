# 第一百一十三章　在高斯周期和上加特征权重：原始性如何排除多余频率

普通 theta 函数的尺度交换只需要一个高斯 Fourier 变换。若给整数 $n$ 加上模 $q$ 的周期特征权重，情况有所改变：先把求和按剩余类分开，就会出现一个有限 Fourier 变换。原始特征的特殊性在于，该变换仍由一个特征标及一个常数描述，非单位频率全部消失。由此既可以处理偶特征，也可以在奇特征的高斯权重中加入一次幂，使正负整数的贡献不相消。

## 113.1 原始特征的有限变换

固定 $q>1$，设 $\chi$ 是[第五十九章](59_dirichlet_character_conductors_and_cyclic_restriction.md)意义下模 $q$ 的原始 Dirichlet 特征。即它在 $U(q)=(\mathbb Z/q\mathbb Z)^\times$ 的群特征不通过任何真因子 $d\mid q$ 的满射 $U(q)\to U(d)$ 下降。在整数上用周期及零值延拓，记 $\bar\chi$ 为逐值复共轭，并写 $e(u)=e^{2\pi iu}$。定义
$$
 T_\chi(k)=\sum_{r=0}^{q-1}\chi(r)e(kr/q),\qquad
 \tau_\chi=T_\chi(1).
$$

**命题 113.1（原始 Gauss 和的频率公式）。** 对每个整数 $k$，
$$
 T_\chi(k)=\bar\chi(k)\tau_\chi,\qquad |\tau_\chi|^2=q .
 \tag{113.1}
$$

**证明。** 若 $k$ 为模 $q$ 的单位，换元 $u=kr$ 将所有余数排列一次，而 $\chi(k^{-1}u)=\bar\chi(k)\chi(u)$（非单位处两边同为零），故第一式成立。若 $\gcd(k,q)=g>1$，令 $d=q/g$ 为真因子。因 $\chi$ 原始，不可能在约化 $U(q)\to U(d)$ 的核上恒一；否则由核上一致性及满射性，可对 $U(d)$ 的元素取任意单位提升，定义一个使 $\chi$ 下降的特征。故存在单位 $b\equiv1\pmod d$ 且 $\chi(b)\ne1$。此时 $q\mid k(b-1)$，所以 $e(kbr/q)=e(kr/q)$。用 $b$ 重排所有模 $q$ 余数，得到 $T_\chi(k)=\chi(b)T_\chi(k)$，于是该和为零；这与 $\bar\chi(k)=0$ 相合。

再用有限 Fourier 正交（例如 (89.1) 的共轭版本），
$$
 \sum_{k=0}^{q-1}|T_\chi(k)|^2=q\sum_{r=0}^{q-1}|\chi(r)|^2=q\varphi(q).
$$
由刚证明的系数公式，左边也等于 $\varphi(q)|\tau_\chi|^2$。因 $\varphi(q)\ge1$，消去它，得第二式。证毕。

记 $\epsilon\in\{0,1\}$ 为满足 $\chi(-1)=(-1)^\epsilon$ 的整数。它存在唯一，因为单位 $-1$ 的平方是一。对 Gauss 和共轭，再以 $-r$ 重排余数，得 $\overline{\tau_\chi}=\bar\chi(-1)\tau_{\bar\chi}=(-1)^\epsilon\tau_{\bar\chi}$。结合模长公式，
$$
 \tau_\chi\tau_{\bar\chi}=(-1)^\epsilon q .
 \tag{113.2}
$$

## 113.2 奇特征为什么需要一次幂权重

对 $t>0$ 定义
$$
 \Theta_\chi(t)=\sum_{n\in\mathbb Z}n^\epsilon\chi(n)e^{-\pi t n^2/q}.
$$
由于多项式乘高斯绝对可求和，此定义良好。$\epsilon=0$ 时 $n^0$ 为常数一，且 $\chi(0)=0$；$\epsilon=1$ 时整数零也贡献零。将 $n$ 换成 $-n$，两次符号 $(-1)^\epsilon$ 相互抵消，故 $\Theta_\chi(t)=2\sum_{n\ge1}n^\epsilon\chi(n)e^{-\pi t n^2/q}$。

取 $h(x)=x^\epsilon e^{-\pi t x^2/q}$。由 (111.1)，当 $\epsilon=0$ 时它的实轴 Fourier 变换为 $\sqrt{q/t}e^{-\pi q\xi^2/t}$。当 $\epsilon=1$ 时，对该表达关于 $\xi$ 作一次导数，再除以 $-2\pi i$，由微分积分交换（被 $|x|e^{-\pi t x^2/q}$ 控制）得
$$
 \widehat h(\xi)
 =(-iq\xi/t)^\epsilon\sqrt{q/t}\,e^{-\pi q\xi^2/t}.
 \tag{113.3}
$$
一次幂权重变成一个虚数频率因子，这正对应奇偶性带来的额外尺度。

## 113.3 按剩余类周期化

令 $H(r)=\sum_{\ell\in\mathbb Z}h(r+q\ell)$，为连续的 $q$ 周期函数（在 $0\le r\le q$ 上尾项由多项式乘高斯一致控制）。像第 111.2 节一样，它的第 $k$ 个频率系数是
$$
 \frac1q\int_0^q H(r)e(-kr/q)\,\mathrm dr
 =\frac1q\widehat h(k/q).
$$
由 (113.3) 可知系数绝对可求和，故由第 108.2 节的周期 Fourier 唯一性（令 $r/q$ 为一周期变量），$H(r)=q^{-1}\sum_k\widehat h(k/q)e(kr/q)$。

**定理 113.2（带特征 theta 交换）。** 记
$$
 W_\chi=\frac{\tau_\chi}{i^\epsilon\sqrt q}.
$$
则
$$
 \Theta_\chi(t)=W_\chi\,t^{-1/2-\epsilon}\Theta_{\bar\chi}(1/t),
 \qquad |W_\chi|=1,\quad W_\chi W_{\bar\chi}=1.
 \tag{113.4}
$$

**证明。** 将整数 $n$ 按剩余类 $r$ 分组，相应权重为 $\chi(r)$，故
$$
 \Theta_\chi(t)=\sum_{r=0}^{q-1}\chi(r)H(r)
 =\frac1q\sum_{k\in\mathbb Z}\widehat h(k/q) T_\chi(k).
$$
有限和与绝对收敛级数可交换。用 (113.1) 及 (113.3)，右边化为
$$
 \frac{\tau_\chi}{\sqrt q}t^{-1/2}
 \sum_{k\in\mathbb Z}(-ik/t)^\epsilon\bar\chi(k)e^{-\pi k^2/(qt)}.
$$
抽出 $(-i)^\epsilon=i^{-\epsilon}$ 与 $t^{-\epsilon}$ 即得交换式。模长、与共轭特征的常数乘积由 (113.1)、(113.2) 直接给出。证毕。

例如模四的非主实特征 $\chi(1)=1,\chi(3)=-1$ 是原始奇特征（不能下降到模二的平凡单位群），其 Gauss 和为 $i-(-i)=2i$，所以 $W_\chi=1$。相应的交换式为 $\Theta_\chi(t)=t^{-3/2}\Theta_\chi(1/t)$。它与普通 theta 变换中的 $t^{-1/2}$ 相比，多出了一次幂尺度，正是权重 $n$ 的 Fourier 变换造成的。

## 习题

<div data-mb-exercise="ch113-ex01">

取模三非主实特征 $\chi(1)=1,\chi(2)=-1$，证明它原始，求 $\tau_\chi$、$\epsilon$、$W_\chi$。

</div>

<div data-mb-exercise="ch113-ex02">

取模八实特征，在单位余数 $\pm1$ 上值为一、$\pm3$ 上值为负一。确认它是原始偶特征，并求其 $W_\chi$。提示：约化到模四的核包含余数五。

</div>

<div data-mb-exercise="ch113-ex03">

对模四的主特征，直接计算 $T_\chi(1)$ 与 $T_\chi(2)$，说明 (113.1) 中非单位频率消失的结论为什么不能省略原始性。

</div>

<div data-mb-exercise="ch113-ex04">

对实原始特征 $\chi$，假设 $W_\chi=1$。利用 (113.4) 在 $t=1$ 处求导，得到 $\Theta_\chi'(1)$ 与 $\Theta_\chi(1)$ 的关系，并改写为带 $n^{\epsilon+2}$ 权重的高斯和。

</div>

<div data-mb-exercise="ch113-ex05">

在模五单位群取特征由 $\chi(2)=i$ 确定。证明该特征原始，列出四个非零余数上的值，再用两个正弦项表示其 Gauss 和与 $W_\chi$，说明后者不为实数。

</div>
