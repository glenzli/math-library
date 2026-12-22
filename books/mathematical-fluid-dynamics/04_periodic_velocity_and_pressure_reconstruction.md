# 第四章　在周期平面上，由涡量找回速度和压力

给水槽底部贴一张方格纸，记录每一点附近的小叶片转得多快。现在让整张速度图再叠上一阵匀速水平漂流。叶片随水流经过探头的时刻变了，而在同一瞬间，两份速度图的涡量完全一样。反过来，从转动的图能恢复多少速度？在没有墙、但四周周期相接的平面上，唯一漏掉的正是这股整体漂流。

找到速度还不是结束。第三章用取旋度消去了压力；若要从一份随时间变化的涡量回到原来的动量方程，就得说明被消去的压力怎样找回。求两次 Poisson 方程看起来像同一件事，实际上，一次是在读出速度，另一次是在修正加速度。

## 4.1 平均值与非零频率

**定义 4.1（周期平面、平均值与傅里叶系数）。** 以 $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$ 表示两个方向都以 $2\pi$ 为周期的平面；其上的光滑函数用定义在 $\mathbb R^2$ 上的光滑周期函数理解。记位置 $z=(x,y)$，并约定 $\partial_1=\partial_x$、$\partial_2=\partial_y$。记频率 $k=(k_1,k_2)\in\mathbb Z^2$，并令 $k\cdot z=k_1x+k_2y$、$|k|^2=k_1^2+k_2^2$。对连续标量函数 $f$ 定义
$$
\langle f\rangle=\frac{1}{(2\pi)^2}\int_0^{2\pi}\int_0^{2\pi}f(x,y)\,dx\,dy,
\qquad
\widehat f(k)=\langle f(z)e^{-ik\cdot z}\rangle .
$$
向量场的平均值与系数都逐分量定义。这里 $\widehat f(0)=\langle f\rangle$；下文的平方范数用归一化面积，即 $\|f\|_2^2=\langle|f|^2\rangle$。

周期函数的一阶偏导平均值为零：沿相应坐标先积分，边上的函数值彼此抵消。因此周期速度的涡量平均值必为零，周期 Laplace 方程的右端也必须满足同样的条件。实际解式还需要知道：把每个非零系数除以 $|k|^2$ 后，确实得到一份光滑函数。

**定理 4.2（周期 Poisson 方程）。** 对实值 $f\in C^\infty(\mathbb T^2)$，方程 $-\Delta h=f$ 有光滑实值周期解，当且仅当 $\langle f\rangle=0$。在可解时，满足 $\langle h\rangle=0$ 的解唯一，且
$$
h(z)=\sum_{k\in\mathbb Z^2\setminus\{0\}}\frac{\widehat f(k)}{|k|^2}e^{ik\cdot z}.
\tag{4.1}
$$
若 $f$ 对开时间区间 $I$ 上的时间和空间联合光滑，且每一时刻平均值为零，式（4.1）的 $h$ 在 $I\times\mathbb T^2$ 上也联合光滑。

**证明。** 必要性由周期积分得到。对每个整数 $M\ge 0$ 分部积分，有
$$
(1+|k|^2)^M\widehat f(k)=\widehat{(1-\Delta)^M f}(k).
$$
右端绝对值不超过 $\langle|(1-\Delta)^M f|\rangle$。因此任意固定阶数的空间逐项导数，都可取足够大的 $M$，使各项绝对值上界在 $\mathbb Z^2$ 上可和。例如按 $j=\max(|k_1|,|k_2|)\ge1$ 分层，第 $j$ 层有 $8j$ 个频率，而 $|k|\ge j$。对 $f$ 的时间导数重复估计，所需常数在每个紧时间区间上一致有界。由一致收敛与逐项求导定理，候选 $h$ 联合光滑；$k$ 和 $-k$ 的系数共轭，故 $h$ 为实值。

还要确认用系数构造的级数等于原来的函数。这里用到《Fourier 分析与调和分析》定理 2.7 的一维结论：连续的 $2\pi$ 周期函数的 Fejér 平均一致收敛于它。因此，若所有一维傅里叶系数为零，函数就为零。对两个变量，若连续的 $g$ 所有二维系数为零，固定 $k_1$ 后，先把 $g(x,y)e^{-ik_1x}$ 对 $x$ 取平均，所得连续 $y$ 函数的所有系数为零，所以这个函数恒为零。再固定 $y$，对 $x$ 应用同一结论，就得到 $g=0$。现在逐项计算式（4.1）的 $-\Delta h$，它与 $f$ 的全部系数都相同，所以二者相等。若两个归一化解之差的 Laplace 算子为零，分部积分给出所有非零系数为零；零频也为零，故差为零。

下面还会用到光滑函数的平方范数公式 $\|f\|_2^2=\sum_k|\widehat f(k)|^2$。上述估计也保证 $f$ 自己的傅里叶级数绝对一致收敛；用系数唯一性识别其和，再对有限和用指数函数的正交性，最后取极限即可。向量场的公式由逐分量相加得到。

## 4.2 唯一漏掉的是整体漂流

沿用定义 2.3 的流函数符号，写 $\nabla^\perp h=(\partial_y h,-\partial_x h)$，沿用定义 2.6 的涡量符号 $\operatorname{curl}\mathbf u=\partial_x u_2-\partial_y u_1$。一个周期流函数的两个偏导平均值都是零，所以它不可能表示非零的平均漂流。加上漂流以后，剩下的问题是还有没有别的同涡量速度。

**定理 4.3（由涡量和平均速度重建）。** 设 $\omega\in C^\infty(\mathbb T^2;\mathbb R)$，且 $\langle\omega\rangle=0$，给定 $m\in\mathbb R^2$。唯一满足
$$
\nabla\cdot\mathbf u=0,\qquad \operatorname{curl}\mathbf u=\omega,\qquad \langle\mathbf u\rangle=m
$$
的光滑周期速度场是
$$
\mathbf u=m+\nabla^\perp\psi,\qquad -\Delta\psi=\omega,\qquad \langle\psi\rangle=0 .
\tag{4.2}
$$
它的波动部分满足
$$
\|\mathbf u-m\|_2^2
=\langle\psi\,\omega\rangle
=\sum_{k\ne0}\frac{|\widehat\omega(k)|^2}{|k|^2},
\qquad
\|\nabla\mathbf u\|_2^2=\|\omega\|_2^2 .
\tag{4.3}
$$
这里 $\|\nabla\mathbf u\|_2^2$ 是四个一阶空间偏导平方的平均值之和。

**证明。** 用定理 4.2 求 $\psi$。混合偏导交换律给出 $\operatorname{div}(\nabla^\perp\psi)=0$；由命题 2.7，涡量为 $-\Delta\psi=\omega$，且偏导的平均值为零。反过来，两份候选速度之差 $\mathbf w$ 的平均值、散度和涡量都为零。对 $k\ne0$，散度和涡量的系数分别给出
$$
k_1\widehat w_1(k)+k_2\widehat w_2(k)=0,\qquad
-k_2\widehat w_1(k)+k_1\widehat w_2(k)=0 .
$$
这组方程的行列式为 $|k|^2>0$，故非零系数都为零；零频由平均值为零给出。由系数唯一性，$\mathbf w=0$。

周期分部积分给出 $\|\mathbf u-m\|_2^2=\|\nabla\psi\|_2^2=\langle\psi(-\Delta\psi)\rangle$。同时对 $k\ne0$，有 $\widehat{\mathbf u}(k)=i(k_2,-k_1)\widehat\omega(k)/|k|^2$。把其模平方、以及乘以 $|k|^2$ 后的模平方，分别代入平方范数公式，得到式（4.3）。

这两个式子揭示了两种读数的差别：相同幅度的涡量摆在更高频率上，对速度平方平均值的贡献越小；对速度导数平方平均值的贡献却一样。另一个区别是，压力可以加一个仅依赖时间的常数而不影响速度，平均漂流则真会改变质点运动，不是记号上的自由。

## 4.3 压力让加速度恢复成完整方程

假如每一时刻都按式（4.2）组装出速度，而给出的涡量确实按它输运，那么动量方程左端的旋度应为零。只知道它无旋还不够：恒定非零向量场也无旋，却不可能是周期函数的梯度。要找回压力，必须先核对加速度的平均值。

**定理 4.4（周期 Euler 方程的涡量形式）。** 给定开时间区间 $I$、常向量 $m\in\mathbb R^2$ 和实值 $\omega\in C^\infty(I\times\mathbb T^2)$，设 $\langle\omega(t,\cdot)\rangle=0$，由式（4.2）逐时刻构造 $\mathbf u$。则
$$
\partial_t\omega+\mathbf u\cdot\nabla\omega=0
\tag{4.4}
$$
当且仅当存在光滑周期压力 $p$，使 $(\mathbf u,p)$ 满足第三章的无体力不可压 Euler 方程（3.1）。平均值为零的压力唯一，由
$$
-\Delta p=\nabla\cdot\bigl((\mathbf u\cdot\nabla)\mathbf u\bigr),
\qquad \langle p\rangle=0
\tag{4.5}
$$
给出。反过来，任意光滑周期 Euler 流的平均速度都不随时间变。

**证明。** 设 $\mathbf A=(\mathbf u\cdot\nabla)\mathbf u$。因为 $\nabla\cdot\mathbf u=0$，$\mathbf A$ 的第 $j$ 个分量等于 $\sum_{\ell=1}^2\partial_\ell(u_\ell u_j)$，积分得 $\langle\mathbf A\rangle=0$。对 Euler 动量方程取平均，又有 $\langle\nabla p\rangle=0$，所以 $\partial_t\langle\mathbf u\rangle=0$。对同一方程取散度、取旋度，分别得到式（4.5）、式（4.4）；旋度计算就是命题 3.2，不涉及矩形边界。

反向设式（4.4）成立，令 $\mathbf H=\partial_t\mathbf u+\mathbf A$。其平均值为 $\partial_t m+0=0$，其旋度为 $\partial_t\omega+\mathbf u\cdot\nabla\omega=0$。由于式（4.5）的右端是散度，平均值为零，定理 4.2 给出联合光滑的 $p$。现在 $\mathbf H+\nabla p$ 的平均值和旋度仍为零；其散度也为零，因为 $\nabla\cdot\partial_t\mathbf u=0$ 且 $\Delta p=-\nabla\cdot\mathbf A$。由定理 4.3 的唯一性，$\mathbf H+\nabla p=0$，正是所需动量方程。两个周期压力的梯度若相同，则逐时刻只差一个空间常数；归一化去掉了它。

**例题 4.5（涡量不动，流体仍需要压力）。** 取定常速度 $\mathbf u=(\sin y,\sin x)$。它是流函数 $\psi=\cos x-\cos y$ 的重建速度，且 $\omega=\psi$。因为 $\nabla^\perp\psi\cdot\nabla\psi=0$，式（4.4）成立。但沿流加速度并不为零：
$$
(\mathbf u\cdot\nabla)\mathbf u=(\sin x\cos y,\sin y\cos x) .
$$
这恰好是 $-\nabla(\cos x\cos y)$；因而 $p=\cos x\cos y$，平均值为零。也可以先算 $\nabla\cdot\mathbf A=2\cos x\cos y$，再在频率 $(1,1)$ 和 $(1,-1)$ 上除以 $2$，得到同一结果。若把坐标换为 $z-mt$ 并在速度上加 $m$，$\partial_t$ 对平移多给出的项与 $m\cdot\nabla$ 抵消。于是 $\mathbf u(z-mt)+m$、$p(z-mt)$ 仍满足 Euler 方程，章首的漂流不只是瞬时构造。

最后这个例子也划清了逆向论证的范围：定理 4.4 验证一份已经给出的光滑涡量是否产生 Euler 解，并不保证任意给定初值一定演化成这样的涡量。下一章在同一个周期区域中加上黏性，比较方程两端不同的能量收支。

## 习题

<div data-mb-exercise="ch04-ex01">

**练习 4.1（斜着的单个波形）。** 令 $\omega=3\cos(2x-y)$，给定 $m=(2,-1)$。求归一化流函数与速度，分别算出 $\|\omega\|_2^2$、$\|\mathbf u-m\|_2^2$、$\|\mathbf u\|_2^2$。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（无旋不能代替周期压力）。** 给定开时间区间 $I$ 和光滑的 $m:I\to\mathbb R^2$，令 $\mathbf u(t,z)=m(t)$。验证它在所有时刻有零涡量，因而满足式（4.4）；判定何时存在周期压力使它成为 Euler 流，并给出有解时的归一化压力。若把空间换成 $\mathbb R^2$，又如何？

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（漂流中的剪切）。** 设 $F$ 是光滑、平均值为零的 $2\pi$ 周期函数，$m=(a,b)$ 为常向量。令 $\mathbf u(t,x,y)=(a+F(y-bt),b)$。求涡量、归一化压力，以及从 $t=0$ 时的 $(x_0,y_0)$ 出发的物质轨迹。若 $b\ne0$ 且 $F$ 非常数，固定位置所见的涡量是否随时间变化？

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（整条同频率壳层）。** 设光滑实值 $\psi$ 满足 $\langle\psi\rangle=0$ 和 $-\Delta\psi=\lambda\psi$，其中 $\lambda>0$，令 $\mathbf u=\nabla^\perp\psi$。证明它给出定常 Euler 流，并证明归一化压力可由 $-|\mathbf u|^2/2-\lambda\psi^2/2$ 减去空间平均值得到。对 $\psi=\cos(2x)+2\cos(2y)$，算出具体压力。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（低频处取等，高频处看不见）。** 对定理 4.3 的速度，证明 $\|\mathbf u-m\|_2\le\|\omega\|_2$，并给出取等的全部条件。构造一列平均速度为零且涡量范数固定为 $1$ 的光滑速度场，使速度的范数趋于零，并直接核对散度和涡量。

</div>
