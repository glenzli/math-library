# 第二十六章　加热后，什么时候能看出远端是恒温还是绝热

两条长度相同的胶条，一条末端贴住恒温块，一条末端隔热；刚加热链头时，两次实验几乎一样。时间足够长后，第一条会持续把热送出，第二条却只需要把自己加热一次。这个差别出现的尺度，不是每隔一条边多等同样久。下面把有限链的精确边界导纳与半无限结果放在一起，计算远端影响何时可见，并说明固定远端和绝热远端为何有完全不同的低频首项。

## 26.1　同一个空间根，不同的末端反射

仍取[第二十五章](25_half_line_thermal_admittance_and_square_root_memory.md)的 $\kappa$、初温零和左端输入 $u_0=b(t)$，现在只有内点 $1,\ldots,N$，$N\ge1$。固定远端用 $u_{N+1}=0$；绝热远端用 $u_{N+1}=u_N$，即最后一条边热流为零。两者都以 $\kappa(b-u_1)$ 为左端流入。令 $a=-\log r(s)>0$，则
$$
            \cosh a=1+\frac{s}{2\kappa}.
\tag{26.1}
$$
这可直接从上一章的特征根关系 $r+r^{-1}=2+s/\kappa$ 读出。

**定理 26.1（有限链的两个精确导纳）。** 分别令 $M_D=N+1$、$M_I=N+\tfrac12$。固定、绝热远端的左端导纳为
$$
\begin{aligned}
 Y_D(s)&=\kappa\big[1-\cosh a+\sinh a\,\coth(M_Da)\big],\\
 Y_I(s)&=\kappa\big[1-\cosh a+\sinh a\,\tanh(M_Ia)\big].
\end{aligned}
\tag{26.2}
$$

**证明。** 变换后的内点仍满足上一章的二阶差分方程，故为 $e^{an},e^{-an}$ 的线性组合。固定远端时，归一化解为
$$
                  U_n/B=\frac{\sinh((M_D-n)a)}{\sinh(M_Da)}.
$$
它在 $n=0$ 为一，在 $n=N+1$ 为零。绝热时取
$$
                  U_n/B=\frac{\cosh((M_I-n)a)}{\cosh(M_Ia)}.
$$
这一次 $n=N,N+1$ 的自变量分别为 $a/2,-a/2$，余弦双曲函数的偶性给两端读数相同。两个式子都是对响应系数的表示，不要求在数值上除以一个可能为零的 $B$；若 $B=0$，直接令全解为零。两条件各自唯一确定二阶差分解。最后把 $n=1$ 的两个式子用减法公式展开，代进 $Y=\kappa(1-U_1/B)$ 得到 (26.2)。

## 26.2　极端低频读出热导和容量

**命题 26.2（远端的低频首项与有限长度误差）。** 固定 $N$ 让 $s\downarrow0$，有
$$
              Y_D(s)\longrightarrow\frac{\kappa}{N+1},\qquad
              Y_I(s)=Ns+O(s^2).
\tag{26.3}
$$
对每个 $s>0$，还有 $Y_D(s)>Y_\infty(s)>Y_I(s)$，差值准确为
$$
 Y_D-Y_\infty=\frac{2\kappa\sinh a}{e^{2M_Da}-1},\qquad
 Y_\infty-Y_I=\frac{2\kappa\sinh a}{e^{2M_Ia}+1}.
\tag{26.4}
$$

**证明。** 当 $s\to0$，式 (26.1) 给 $a^2=s/\kappa+O(s^2)$。固定端由 $\sinh a\sim a$ 与 $\coth(M_D a)\sim1/(M_D a)$ 得静态热导 $\kappa/M_D$。绝热端有 $1-\cosh a=-a^2/2+O(a^4)$，并且 $\sinh a\tanh(M_I a)=M_I a^2+O(a^4)$，所以 $Y_I=\kappa(M_I-\tfrac12)a^2+O(a^4)=Ns+O(s^2)$。另一方面，$r=e^{-a}=\cosh a-\sinh a$，故半线导纳正是 (26.2) 中把双曲因子换成一的结果。相减后用 $\coth z-1=2/(e^{2z}-1)$、$1-\tanh z=2/(e^{2z}+1)$ 得 (26.4)。

固定温度的另一端让 $N+1$ 条同样的热导边串联，所以最终还有非零热流。绝热时最终每个内点升到输入温度，静态热流为零；一次系数 $N$ 正是 $N$ 个单位热容量之和，与[第二十四章](24_visible_thermal_modes_and_effective_capacity.md)有限图的低频系数一致。式 (26.4) 还说明固定正 $s$ 时，增加长度会以指数速度隐藏远端，但这个指数率随 $s$ 接近零而消失。

## 26.3　过渡取决于长度的平方

**定理 26.3（扩散交叉极限）。** 对固定的 $z>0$，固定端取 $s=\kappa z/M_D^2$，绝热端取 $s=\kappa z/M_I^2$。当 $N\to\infty$，
$$
 \frac{M_D}{\kappa}Y_D\!\left(\frac{\kappa z}{M_D^2}\right)
           \longrightarrow \sqrt z\,\coth\sqrt z,\qquad
 \frac{M_I}{\kappa}Y_I\!\left(\frac{\kappa z}{M_I^2}\right)
           \longrightarrow \sqrt z\,\tanh\sqrt z .
\tag{26.5}
$$
半线在同样缩放下给 $\sqrt z$。这一区别出现在时间量级 $M_D^2/\kappa$ 或 $M_I^2/\kappa$，而非与格点数成正比的时间。

**证明。** 对所用的 $M$，由 (26.1) 得 $\cosh a-1=z/(2M^2)$，从而 $Ma\to\sqrt z$、$M\sinh a\to\sqrt z$，而 $M(1-\cosh a)=-z/(2M)\to0$。将这三项分别代入 (26.2) 即得极限。半线只需把双曲因子换成一即可。这是在 Laplace 参数 $s$ 上导出的尺度：频率分辨尺度 $s$ 的倒数与相应的扩散时间同阶，不表示一个尖脉冲按确定的速度走到了末端。

$\sqrt z\coth\sqrt z$ 在 $z\downarrow0$ 时趋于 $1$，$\sqrt z\tanh\sqrt z$ 则以 $z$ 为主项；$z$ 很大时两者都接近 $\sqrt z$。因此一条很长的有限链并不能在任意低频上用半线近似。在固定长度下把 $s$ 压到很小，边界条件的差别反会最大。式 (26.4) 与缩放式一起使用，可以同时判断远端影响的符号和出现的尺度。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1（只有一个内点）。** 取 $N=1$，不用 (26.2)，直接从内点热平衡算两种 $Y(s)$，核对静态热导和绝热端的一次系数。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2（两个有限端夹住半线）。** 利用有限链的归一化解，独立说明正确的符号是 $Y_D>Y_\infty>Y_I$。固定 $s>0$ 时，给出两种误差趋零的阶。

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3（先把温度等到不再变化）。** 取常输入 $b(t)=b_*$，用稳态差分方程分别求两种远端下的整条温度分布和左端热流，解释为何只靠稳态无法量出绝热链的总容量。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4（固定长度与无限长度的相对误差）。** 固定 $N$，求 $s\downarrow0$ 时 $Y_D/Y_\infty$ 和 $Y_I/Y_\infty$ 的主阶；比较先固定 $s>0$ 令 $N\to\infty$ 的结果。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5（交叉函数的两端）。** 求式 (26.5) 中两个极限函数在 $z\downarrow0$ 的首项，以及除以 $\sqrt z$ 在 $z\to\infty$ 的极限。取 $z=1$ 时，两者相对半线的比值分别是多少？

</div>
