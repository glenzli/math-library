# 第四十二章　水面渐渐安静下来，为什么不意味着波的能量消失

在没有摩擦的无限平面模型中，一次隆起可以产生向外传播的波，同时留下旋转平衡。固定在隆起附近的观测者可能最终看不见振荡，但换成覆盖整个平面的观测仪，波仍占有能量。这个区别究竟有多严格？本章利用连续波数谱证明局部衰减，并找出初始速度为零时高度扰动衰减更快的原因。

## 42.1　同样的平衡投影，换成连续的波数

回到第 5 章的二维线性方程，在平面 $\mathbb R^2$ 上取 $f>0$、$g,H>0$，$c=\sqrt{gH}$。令 $W=(\sqrt H u,\sqrt H v,\sqrt g\eta)^{\mathsf T}$，于是总能量是 $\frac12\|W\|_{L^2}^2$。使用 $\widehat W(k)=\int e^{-ik\cdot x}W(x)\,dx$，逆变换系数为 $(2\pi)^{-2}$。Fourier 生成矩阵和频率为
$$
 M(k)=\begin{pmatrix}0&f&-ick_x\\-f&0&-ick_y\\-ick_x&-ick_y&0\end{pmatrix},
 \qquad \omega(k)=\sqrt{f^2+c^2|k|^2}.
 \tag{42.1}
$$
$M^*=-M$，特征值为 $0,\pm i\omega$。直接由 Cayley–Hamilton 等式 $M^3=-\omega^2M$ 或谱分解可写出正交投影
$$
 P_0=I+\frac{M^2}{\omega^2},\qquad
 P_\pm=\frac12\left(I-P_0\mp\frac{iM}{\omega}\right).
 \tag{42.2}
$$
这里 $P_\pm$ 对应生成矩阵本征值 $\pm i\omega$，而不是第 5 章使用 $e^{-i\omega t}$ 时的频率标记。于是任意有限能量初值 $W_0$ 有唯一连续能量空间解
$$
 \widehat W(t)=P_0\widehat W_0+e^{i\omega t}P_+\widehat W_0+
 e^{-i\omega t}P_-\widehat W_0.
 \tag{42.3}
$$
存在唯一性同命题 41.1：逐波数酉演化再由紧支撑波数截断论证。记 $W_{\mathrm b}=\mathcal F^{-1}P_0\widehat W_0$、$W_{\mathrm w}=W-W_{\mathrm b}$。正交投影保证 $\|W_{\mathrm w}(t)\|_2=\|W_{\mathrm w}(0)\|_2$。

## 42.2　观测者只站在固定范围内

**引理 42.1（径向频率的端点公式）。** 对任意 $a\in C_c^\infty(\mathbb R^2)$，设
$$
 I_a(t,x)=\frac1{(2\pi)^2}\int_{\mathbb R^2}e^{ik\cdot x}a(k)e^{it\omega(k)}\,dk.
$$
对每个有限 $R$，当 $t\to+\infty$，在 $|x|\le R$ 一致有
$$
 I_a(t,x)=\frac{if}{2\pi c^2t}a(0)e^{ift}+O_R(t^{-2}).
 \tag{42.4}
$$
如果 $a$ 在原点附近为零，则 $I_a=O_{R,N}(t^{-N})$ 对任意正整数 $N$ 成立。

**证明。** 极坐标写 $k=r\theta$，$\theta=(\cos\alpha,\sin\alpha)$。把径向变量改为 $s=\omega-f$，于是 $r=\sqrt{2fs+s^2}/c$，$r\,dr=(f+s)ds/c^2$。设
$$
 B_a(s,x)=\frac{f+s}{(2\pi)^2c^2}
   \int_0^{2\pi}e^{ir\theta\cdot x}a(r\theta)\,d\alpha.
$$
角平均是径向变量 $r$ 的光滑偶函数（将 $\alpha$ 平移 $\pi$ 即见），故可在 $r=0$ 写为 $r^2$ 的光滑函数：对任意整数 $m$ 在 $0$ Taylor 展开到充分高的偶次阶，余项及各阶导数的估计给出关于 $r^2$ 的 $m$ 阶连续可微性。因输入振幅光滑紧支撑，$B_a$ 在 $s\ge0$ 光滑、紧支撑；其任意有限阶导数在 $|x|\le R$ 一致有界。又 $B_a(0,x)=fa(0)/(2\pi c^2)$。代换给
$$
 I_a(t,x)=e^{ift}\int_0^\infty e^{its}B_a(s,x)\,ds.
$$
两次分部积分得到
$$
 \int_0^\infty e^{its}B(s)\,ds=
 -\frac{B(0)}{it}+\frac{B'(0)}{(it)^2}
 +\frac1{(it)^2}\int_0^\infty e^{its}B''(s)\,ds .
 \tag{42.5}
$$
由紧支撑与一致导数界，后两项是 $O_R(t^{-2})$。若 $a$ 在零附近消失，所有端点项都为零，任意次数的分部积分给出高速衰减。证毕。

这也是二维非退化驻相的一个具体做法：$\omega$ 的唯一临界点是 $k=0$，Hessian 等于 $(c^2/f)I$。更一般的非径向相位可参考 [András Vasy 的驻相讲义](https://math.stanford.edu/~andras/205C-2.pdf)；这里的特殊径向结构让端点的系数不用套用驻相定理就能算出来。

**定理 42.2（局部强收敛而全局能量不衰减）。** 对任意有限能量初值 $W_0\in L^2(\mathbb R^2;\mathbb R^3)$ 和每个有限 $R$，
$$
 \lim_{t\to+\infty}\|W(t)-W_{\mathrm b}\|_{L^2(\{|x|\le R\})}=0 .
 \tag{42.6}
$$
在全空间能量内积下还有 $W(t)\rightharpoonup W_{\mathrm b}$。然而 $\|W(t)-W_{\mathrm b}\|_2$ 恒等于 $\|W_{\mathrm w}(0)\|_2$；除非初值已是平衡，否则不会全局强收敛。

**证明。** 先假定 $\widehat W_0$ 光滑紧支撑。由 $f>0$，(42.2) 的各矩阵元素在整个波数平面光滑，于是两个波幅 $P_\pm\widehat W_0$ 也光滑紧支撑。逐分量应用引理 42.1 及负相位版本（取共轭可得）知在任意固定球内 $W_{\mathrm w}=O_R(t^{-1})$，从而 (42.6) 成立。对一般初值，取能量范数趋近 $W_0$ 的光滑紧支撑 Fourier 初值序列（实值可通过对称化保持）。由酉性及正交投影的压缩性，每个时刻两组波部分的全空间能量范数距离不超过初值距离。固定近似后令 $t$ 趋无穷，再令误差趋零，就得到 (42.6)。

若 $Z\in L^2$，将它分为固定球内和球外的部分。球内由 (42.6) 及 Cauchy–Schwarz 知内积趋零，球外内积绝对值不超过 $\|W_{\mathrm w}(0)\|_2\|Z\mathbf 1_{\{|x|>R\}}\|_2$，可令 $R$ 够大而任意小。这证明弱收敛；全局范数的陈述由 (42.3) 的正交性直接得到。证毕。

周期模型与无限域模型的区别至此具体可见：周期单模的正弦振荡不会随时间消失，而连续波数谱中不同振荡频率的相位会在局部观测叠加时抵消。这个结论不使用摩擦或能量耗散，也不说每个波数的振幅缩小了。

## 42.3　静止释放的高度为何少掉第一个衰减项

令初始速度为零、初始高度为实函数 $h$，且 $\widehat h\in C_c^\infty(\mathbb R^2)$。于是 $h$ 快速衰减且有任意阶有限矩。将前章的标量高度方程推广到二维，得到
$$
 \widehat\eta_{\mathrm b}=\frac{f^2}{\omega^2}\widehat h,\qquad
 \widehat\eta_{\mathrm w}(k,t)=\frac{c^2|k|^2}{\omega^2}\widehat h(k)\cos(\omega t).
 \tag{42.7}
$$
推导仍是用位涡守恒 $\zeta-f\eta/H=-fh/H$ 消去速度，得 $\eta_{tt}-c^2\Delta\eta+f^2\eta=f^2h$。现在波幅在 $k=0$ 二阶为零；因此通用 $t^{-1}$ 项正好缺失。

**定理 42.3（高度的首项）。** 记 $m_0=\int_{\mathbb R^2}h(x)\,dx$，对每个有限 $R$，在 $|x|\le R$ 一致有
$$
 \eta(x,t)=\eta_{\mathrm b}(x)-
 \frac{m_0}{\pi c^2 t^2}\cos(ft)+O_R(t^{-3}).
 \tag{42.8}
$$

**证明。** 对 (42.7) 的实值振幅，令 $a(k)=(1-f^2/\omega^2)\widehat h(k)$，则 $\eta_{\mathrm w}=\operatorname{Re}I_a$，因为 $a(-k)=\overline{a(k)}$。按引理 42.1 的变量代换，
$$
 B_a(s,x)=\frac{f+s-f^2/(f+s)}{(2\pi)^2c^2}
 \int_0^{2\pi}e^{ir\theta\cdot x}\widehat h(r\theta)\,d\alpha.
$$
第一因子分子在 $s=0$ 为零，导数为 $2$；角积分在 $s=0$ 为 $2\pi m_0$。故 $B_a(0,x)=0$、$B_a'(0,x)=m_0/(\pi c^2)$。在 (42.5) 的余项上再分部积分一次，得到 $O_R(t^{-3})$，而显式项 $B_a'(0,x)/(it)^2$ 为 $-m_0/(\pi c^2t^2)$。乘 $e^{ift}$ 取实部即是 (42.8)。证毕。

如果还要求 $\int h=0$，这个 $t^{-2}$ 项也消失，下一项来自高度矩与观测位置。衰减阶数不是频谱间隙自身决定的；关键是初值投影在最低波数附近消失到什么阶数。

## 42.4　不等到很久也能提取静止分量

对一般有限能量解，定义时间平均 $\bar W_T=T^{-1}\int_0^T W(t)\,dt$，它是能量空间中的 Bochner 积分。由 (42.3) 两支波的平均乘子为 $(e^{\pm i\omega T}-1)/(\pm i\omega T)$；其绝对值不超过 $2/(fT)$。因此
$$
 \|\bar W_T-W_{\mathrm b}\|_2\le
 \min\{1,2/(fT)\}\|W_{\mathrm w}(0)\|_2.
 \tag{42.9}
$$
这个全局强收敛结论对周期域也成立（只需把 Fourier 积分换成求和）。它描述的是平均测量，不是原瞬时状态失去能量。这里所做的是在给定的线性均匀模型内严格区分三种结论：局部观察、全空间能量和时间平均。

## 习题

<div data-mb-exercise="ch42-ex01">

**42.1　三组投影没有遗漏任何波。** 从 $M^*=-M$ 和 $M^3=-\omega^2M$ 验证 (42.2) 中三个矩阵是正交投影，互相正交且相加为恒等。核对 $MP_\pm=\pm i\omega P_\pm$，写出 $k=0$ 时 $P_0$。

</div>

<div data-mb-exercise="ch42-ex02">

**42.2　去掉最低波数之后。** 若波幅的 Fourier 支撑包含在 $r_1\le|k|\le r_2$，$0<r_1<r_2<\infty$，并且波幅光滑，证明局部的瞬时振荡部分对任意整数 $N>0$ 都有 $O_{R,N}(t^{-N})$ 衰减。解释为何这仍不足以得到全局能量衰减。

</div>

<div data-mb-exercise="ch42-ex03">

**42.3　零高度积分的下一项。** 设 (42.7) 的初始 $h$ 实值、径向，$\widehat h$ 光滑紧支撑，且 $\int h=0$。记 $m_2=\int|y|^2h(y)\,dy$。在固定位置 $x=0$ 推导 $\eta_{\mathrm w}(0,t)$ 的 $t^{-3}$ 首项，给出 $O(t^{-4})$ 余项。

</div>

<div data-mb-exercise="ch42-ex04">

**42.4　能量在哪里。** 对一般非零波部分初值，使用定理 42.2 证明对每个固定 $R<\infty$，$\lim_{t\to\infty}\int_{|x|>R}|W_{\mathrm w}(x,t)|^2\,dx=\|W_{\mathrm w}(0)\|_2^2$。这与逐点衰减是否矛盾？说明为何这个结论不能立刻推广到随 $t$ 无限增长的 $R(t)$。

</div>

<div data-mb-exercise="ch42-ex05">

**42.5　平均与瞬时值的差别。** 对有限能量初值证明 (42.9) 的误差界；再在周期平面选一个空间均匀、非零初始速度且高度为零的解，计算它的时间平均以及瞬时范数。指出时间平均在什么时长恰好为零。

</div>

[查看习题解答](SOLUTIONS.md#第四十二章)
