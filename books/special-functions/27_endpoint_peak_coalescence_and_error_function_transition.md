# 第二十七章　一个 Gaussian 峰挪过端点，留下的是哪一截

设想一个窄下去的钟形峰正在移向积分区间的左边缘。峰心还在区间里时，把它看成完整 Gaussian 是好近似；峰心远到外面时，积分却只剩一个端点尾巴。两者之间没有突然截断。必须先把峰及端点同时放到同一张放大图上，此时留下多少是一个误差函数，且过渡速度由峰宽而不是原区间长度决定。

## 27.1 半段 Gaussian 决定了过渡变量

先看精确模型
$$
 I(\lambda,a)=\int_0^\infty e^{-\lambda(t-a)^2/2}\,\mathrm dt
  =\lambda^{-1/2}H_0(\sqrt\lambda a),\qquad
 H_j(s)=\int_{-s}^\infty x^j e^{-x^2/2}\,\mathrm dx .
 \tag{27.1}
$$
其中
$$
 H_0(s)=\sqrt{\pi/2}\operatorname{erfc}(-s/\sqrt2),\qquad
 H_1(s)=e^{-s^2/2},\qquad
 H_j(s)=(-s)^{j-1}e^{-s^2/2}+(j-1)H_{j-2}(s)\quad(j\ge2).
 \tag{27.2}
$$
递推来自 $x e^{-x^2/2}=-(e^{-x^2/2})'$ 的分部积分。特别地，$s=0$ 时恰留下半段 Gaussian；$s$ 正而很大时几乎全部留下，$s$ 负而很大绝对值时只剩尾端。把 $a$ 用 $\lambda^{-1/2}$ 缩放，是因为它改变的是积分下限离峰心多少个 Gaussian 宽度。

对于 $s=-u$、$u>0$，直接再分部积分可得
$$
 H_0(-u)=\frac{e^{-u^2/2}}u-\int_u^\infty\frac{e^{-x^2/2}}{x^2}\,\mathrm dx
        =\frac{e^{-u^2/2}}u[1+O(u^{-2})]\quad(u\to\infty).
 \tag{27.3}
$$
因此固定 $a<0$ 时，模型的首项为 $e^{-\lambda a^2/2}/(\lambda|a|)$，和[上一章](26_watson_lemma_and_laplace_normal_coordinates.md)的常规端点尺度一致；固定 $a>0$ 则回到 $\sqrt{2\pi/\lambda}$。普通内部峰公式在 $a=0$ 会多算一个因子二，普通端点公式在 $a\to0^-$ 又会把分母 $|a|$ 误扩大；(27.1) 没有这种不连续。

## 27.2 非线性相位也能把端点带进标准坐标

设所求积分为 $I_a(\lambda)=\int_0^L e^{-\lambda\phi_a(t)}\psi_a(t)\,\mathrm dt$。假设相位和振幅都能光滑延拓到端点左侧的一段区间，随小参数 $a$ 光滑依赖；在该延拓里驻点写作 $t=a$，有 $\phi_a'(a)=0$，且在固定邻域内 $\phi_a''(t)\ge c_0>0$。再假设在 $t\in[0,L]$ 离开零点的固定小邻域后，$\phi_a(t)-\phi_a(a)$ 有统一的正下界。最后缩小 $a$ 的取值范围，保证下列标准坐标在包含 $t=0,a$ 的邻域上统一可逆：
$$
 y_a(t)=(t-a)\left[\,2\int_0^1(1-v)\phi_a''(a+v(t-a))\,\mathrm dv\right]^{1/2}.
 \tag{27.4}
$$
它来自 Taylor 公式的积分余项，满足 $\phi_a(t)-\phi_a(a)=y_a(t)^2/2$。记 $t_a(y)$ 为反函数，$b_a(y)=\psi_a(t_a(y))t_a'(y)$，并把下限写成
$$
 s_a=-\sqrt\lambda\,y_a(0).
 \tag{27.5}
$$

**定理 27.1（峰心靠近端点的一致展开）。** 在 $a$ 足够小且上述假设保持统一时，对任意固定正整数 $N$，
$$
 I_a(\lambda)=e^{-\lambda\phi_a(a)}\left[
  \sum_{j=0}^{N-1}\frac{b_a^{(j)}(0)}{j!}\lambda^{-(j+1)/2} H_j(s_a)
      +O(\lambda^{-(N+1)/2})\right],
 \tag{27.6}
$$
括号中的绝对余项可对 $a$ 统一。尤其在 $|s_a|\le S$ 的过渡窗中，若 $|b_a(0)|$ 有正下界，首项还具有相对 $O(\lambda^{-1/2})$ 的精度。

**证明。** 用 (27.4) 换元后将积分截到一个统一的正 $y$ 上端点，剩下的积分由相位间隙控制。局部积分再令 $x=\sqrt\lambda\, y$，下限精确是 $-s_a$。将 $b_a(y)$ 在零点展开到 $N-1$ 阶，逐项换元，并把每个多项式项的上端延到 $\infty$；因此遇到的是 (27.1) 的矩。余项由
$$
 C\lambda^{-(N+1)/2}\int_{-s_a}^{\infty}|x|^N e^{-x^2/2}\,\mathrm dx
 \le C\lambda^{-(N+1)/2}\int_{\mathbb R}|x|^N e^{-x^2/2}\,\mathrm dx
$$
控制。固定过渡窗上 $H_0(s_a)$ 有正下界，第一项的量级因而不会被小尾部吞掉，最后的相对误差说法成立。$\square$

这里的参数不是机械地取 $\sqrt\lambda a$。若曲率不是一或相位有三次项，下限应精确用 (27.5)；它的首阶才近似于 $\sqrt{\lambda\phi_a''(a)}\,a$。也不能把括号中的统一绝对余项拿去保证固定 $a<0$ 时仍然相对准确：那一边 $H_0(s_a)$ 已经指数小，端点密度可能和延拓到峰心的密度显著不同。一般的峰—端点合并术可参看 [NIST DLMF §2.3(v)](https://dlmf.nist.gov/2.3#v)。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1　在线性振幅中直接认出两个矩。** 对 $\psi(t)=1+bt$，求 $\int_0^\infty e^{-\lambda(t-a)^2/2}\psi(t)\,\mathrm dt$ 的精确表达式，写成 $H_0,H_1$ 的组合。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2　过渡窗中的二次矩。** 从定义推导 $H_2(s)$，求 $s=0$ 时 $H_0,H_1,H_2$ 的值。说明 $s\ne0$ 时为什么不能像内部峰那样直接丢掉一次项。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3　峰心固定在外面，用端点法再算一遍。** 设 $a<0$ 固定。改用端点相位坐标 $y=|a|t+t^2/2$，用 Watson 公式求 (27.1) 的前两项，并比较 (27.3) 的领先项。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4　非线性端点坐标造成一个额外修正。** 在固定小区间 $[0,L]$，取 $\phi_a(t)=((t-a)+c(t-a)^2)^2/2$、$\psi_a=1$，其中 $|c|(L+|a|)$ 足够小以保证正常坐标单调。令 $a=A/\sqrt\lambda$，在 $A$ 有界时求积分到 $\lambda^{-1}$ 的两项。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5　绝对误差小，不等于外侧相对误差小。** 固定 $a<0$，考虑平方相位及振幅 $\psi(t)=1+(t-a)$。如果只保留 (27.6) 中 $b_a(0)H_0(s_a)$ 的项，求真实积分与这个近似的比的极限；解释为何这不违背定理。

</div>
