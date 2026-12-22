# 第七章　把谱线展宽以后，还能从吸收恢复色散吗

给第四章的时间积分乘上 $e^{-\eta t}$，会把每根谱线抹成一个宽度由 $\eta$ 控制的峰。若记录的只有展宽后的吸收曲线，能否重建同一分辨率下的实部？还能不能以展宽谱求总和规则？答案有两层：吸收和色散仍然是一对，某些积分保持不变，但带着另一些频率权重积分时，人工长尾就会进入总账。

## 7.1 同一条因果曲线的两部分

继续用 $\chi(z)=\chi_{BB}(z)$（$\operatorname{Im}z>0$），定义有符号的谱 $\nu=\sum_d g_d(\delta_d-\delta_{-d})$，所以 $D_B=\pi\nu$。按（4.6），
$$
\chi(z)=\int_{\mathbb R}\frac{\nu(ds)}{s-z}.
\tag{7.1}
$$
把 $\eta>0$ 固定，记 $R_\eta(x)=\operatorname{Re}\chi(x+i\eta)$、$A_\eta(x)=\operatorname{Im}\chi(x+i\eta)$。$R_\eta$ 为偶函数，$A_\eta$ 为奇函数；这可由正、负频率的成对公式立即检查。$\nu(\mathbb R)=0$ 还意味着 $\chi(z)=O(|z|^{-2})$ 当 $|z|\to\infty$ 离开有限谱线的有界区域时。以下主值均指在 $s=x$ 附近对称去掉 $(x-\delta,x+\delta)$ 后让 $\delta\downarrow0$；无穷远处所用积分已经绝对收敛。

**定理 7.1（固定展宽下的色散关系）。** 对每个实 $x$，
$$
R_\eta(x)=\frac1\pi\operatorname{PV}\int_{\mathbb R}\frac{A_\eta(s)}{s-x}\,ds,\qquad
A_\eta(x)=-\frac1\pi\operatorname{PV}\int_{\mathbb R}\frac{R_\eta(s)}{s-x}\,ds .
\tag{7.2}
$$
更一般地，若 $\operatorname{Im}z>0$，则
$$
\chi(z+i\eta)=\frac1\pi\int_{\mathbb R}\frac{A_\eta(s)}{s-z}\,ds .
\tag{7.3}
$$

**证明。** 令 $F(z)=\chi(z+i\eta)$，它在上半平面及实轴邻域解析、在大半圆上为 $O(|z|^{-2})$。闭合上半平面作 Cauchy 积分，得到 $F(z)=\frac1{2\pi i}\int F(s)/(s-z)\,ds$，因为弧积分趋零。在下半平面，函数 $\overline{F(\bar z)}$ 解析并有同样的远场界。对实轴上的 $\overline{F(s)}/(s-z)$ 闭合下半平面时，$z$ 不在内部，所以积分为零。两式相减，$F(s)-\overline{F(s)}=2i A_\eta(s)$，即得（7.3）。

为得到边界关系，可从 $F$ 的 Cauchy 公式令 $z=x+iy$，$y\downarrow0$。分解 $(s-x-iy)^{-1}$ 为实核 $(s-x)/((s-x)^2+y^2)$ 加上虚核 $iy/((s-x)^2+y^2)$。对实核，在关于 $x$ 对称的邻域先减去常数 $F(x)$，该常数的积分等于零；余项因 $F$ 光滑可用支配收敛，得到 $\operatorname{PV}\int F(s)/(s-x)\,ds$。虚核是积分为 $i\pi$ 的近似恒等核，与 $F$ 积分趋于 $i\pi F(x)$。因此
$$
F(x)=\frac1{2\pi i}\left(\operatorname{PV}\int_{\mathbb R}\frac{F(s)}{s-x}\,ds+i\pi F(x)\right).
$$
将右边的半份 $F(x)$ 移到左边，再分离实虚部，得（7.2）。分母写成 $s-x$、时间变换使用 $e^{izt}$，这两个约定一起定出了式中的符号。可参阅 [Tokmakoff 的线性响应课程讲义](https://ocw.mit.edu/courses/5-74-introductory-quantum-mechanics-ii-spring-2009/resources/mit5_74s09_lec07/) 对 Kramers–Krönig 色散关系的表述。

直观上，展宽后的吸收曲线 $A_\eta$ 可以重建同一 $\eta$ 的 $R_\eta$，或者用（7.3）再增大展宽。它仍不记录与 $B$ 有关的静态零频热涨落，因为那一项在转到 $\nu$ 时已被交换子消掉了。

## 7.2 三种权重下的积分账

由式（4.7），$A_\eta$ 在正频率上非负，可记
$$
L_\eta(s)=\frac{\eta}{s^2+\eta^2},\qquad
A_\eta(s)=\sum_d g_d\bigl(L_\eta(s-d)-L_\eta(s+d)\bigr).
$$
**命题 7.2（三种展宽谱总量）。** 对 $\eta>0$，
$$
\begin{aligned}
\int_0^\infty A_\eta(s)\,ds
 &=2\sum_d g_d\arctan(d/\eta),\\
\frac2\pi\int_0^\infty s A_\eta(s)\,ds
 &=M_1,\\
\frac2\pi\int_0^\infty \frac{A_\eta(s)}s\,ds
 &=\chi(i\eta)=F(\eta^2).
\end{aligned}
\tag{7.4}
$$
其中 $M_1,F$ 沿用第六章的定义，第三式不是说这个量等于无展宽的动力学零频值。

**证明。** 第一式对每条谱线用反正切原函数积分，两个正半轴的积分分别是 $\pi/2+\arctan(d/\eta)$、$\pi/2-\arctan(d/\eta)$，相减即得。展宽后，有一部分正频线被抹到负频，再与负频线抵消；所以正半轴面积并不保持。

第二式需要先把正、负成对的谱线相减，因为单个 Lorentz 峰的一阶矩并不绝对可积。成对表达的尾部为 $O(|s|^{-3})$，故乘 $s$ 后可积。对一个中心 $d$，在对称截断区间 $[-U,U]$ 内令 $u=s-d$，得到
$$
\int_{-U}^{U}s L_\eta(s-d)\,ds
=\frac{\eta}{2}\log\frac{(U-d)^2+\eta^2}{(U+d)^2+\eta^2}
+d\left(\arctan\frac{U-d}{\eta}+\arctan\frac{U+d}{\eta}\right)
\longrightarrow \pi d .
$$
中心改成 $-d$ 时极限为 $-\pi d$，所以成对的全轴积分为 $2\pi d$。被积函数 $sA_\eta(s)$ 是偶函数，正半轴占一半，再乘 $2/\pi$ 得 $M_1$。最后，式（7.2）在 $x=0$ 处给第三式：$A_\eta$ 奇且光滑，$A_\eta(s)/s$ 在零附近有界且为偶函数，故主值此时可改成普通正半轴积分。$\chi(i\eta)$ 为实数，由（6.2）正是 $F(\eta^2)$。

**例题 7.3（同一线的三种不同变化）。** 若只有频率 $d$、正频权重 $g>0$ 的一条线，把展宽设为 $\eta=d$。正频面积为 $\pi g/2$，只有未展宽正频面积 $\pi g$ 的一半；以频率作权重的第二个量却始终等于 $2dg$。以频率倒数作权重的第三个量是 $g/d$，比无展宽的动力学零频响应 $2g/d$ 小了一半。这些区别完全来自读取方式，不表示系统新增了一条物理耗散过程。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　对单个核 $L_\eta(s-d)$，直接用留数法或分式分解验证 $\pi^{-1}\int_{\mathbb R}L_\eta(s-d)/(s-z)\,ds=1/(d-z-i\eta)$（$\operatorname{Im}z>0$）。并解释为何在 $x=d$，$\pi^{-1}\operatorname{PV}\int L_\eta(s-d)/(s-x)\,ds=0$。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　对只有一条线的情形，求正频面积等于未展宽面积的比例 $q$ 时的 $\eta/d$，其中 $0<q<1$。核对 $q=1/2$ 的结果。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　若有至少一根权重正的谱线，证明对固定 $\eta>0$ 有 $\lim_{s\to+\infty}s^3 A_\eta(s)=4\eta\sum_d d\,g_d$，并说明为何 $\int_0^\infty s^2 A_\eta(s)\,ds$ 发散。这个结果与未展宽谱只有有限多个点质量是否矛盾？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　令 $P_\tau(s)=\tau/(\pi(s^2+\tau^2))$，$\tau>0$。用式（7.3）证明 $P_\tau*A_\eta=A_{\eta+\tau}$，并逐项解释总展宽参数为何是相加而不是相乘。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　取 $g_1=1/3,g_2=1/2$，令 $\eta=1$。计算 $\int_0^\infty A_\eta(s)s^{-1}\,ds$ 和 $\int_0^\infty s A_\eta(s)\,ds$，再求无展宽的动力学零频响应。仅凭这些读数，能否断定等温零频响应与动力学零频响应相等？

</div>
