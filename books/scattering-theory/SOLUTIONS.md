# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 题解。** 由波速公式和定义 1.2，$c_-=2$、$c_+=1/2$，所以 $k_-=1$、$k_+=4$。两侧的阻抗却相同，都是 $2$。命题 1.3 给出 $r=0$、$\tau=1$，命题 1.5 给出 $R=0$、$T=1$。因此 $B=0$、$C=a$，实际位移为
$$
u(x,t)=
\begin{cases}
a\cos(x-2t),&x<0,\\
a\cos(4x-2t),&x>0.
\end{cases}
$$
两侧的端点位移都是 $a\cos(2t)$。求空间导数后，左、右端点的斜率分别是 $a\sin(2t)$ 和 $4a\sin(2t)$。乘上各自的 $K$，两侧内力都是 $4a\sin(2t)$，故式 (1.2) 的两条匹配条件都成立。但在 $t=\pi/4$ 时，斜率分别为 $a$ 和 $4a$，并不相等。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 题解。** 命题 1.3 说明 $r$ 为实数，命题 1.5 给出 $R=r^2$，故 $r=1/3$ 或 $r=-1/3$。由 $r=(1-\eta)/(1+\eta)$ 解得 $\eta=(1-r)/(1+r)$。再用 $\tau=1+r$ 和 $T=1-R$，得到
$$
(\eta,\tau,T)=\left(\frac12,\frac43,\frac89\right)
\quad\text{或}\quad
(\eta,\tau,T)=\left(2,\frac23,\frac89\right).
$$
这两组都能实现：将 $K_-$ 和 $\rho_-$ 同时乘以所需的正数 $\eta$，作为右杆参数，阻抗就会乘以 $\eta$。反相表示 $r<0$，因此符合附加测量的是第二组。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 题解。** 由命题 1.3，$r=-1/2$、$\tau=1/2$，故左杆的两列实位移为
$$
u_\to=a\cos(k_-x-\omega t),\qquad
u_\leftarrow=-\frac a2\cos(k_-x+\omega t).
$$
在给定的 $(x_0,t_0)$，两个余弦的相位分别为 $-\pi$ 和 $\pi/2$，对应的时间导数分别为 $0$ 和 $a\omega/2$。由式 (1.8)，
$$
J(x_0,t_0)=-\frac14 Z_-a^2\omega^2.
$$
但由式 (1.6)，该截面上的周期平均能流为
$$
\frac{\omega^2 Z_-}{2}\left(a^2-\frac{a^2}{4}\right)
=\frac38 Z_-a^2\omega^2>0.
$$
接头右侧只有右行波，端点速度为 $-(a\omega/2)\sin(\omega t)$。由式 (1.8) 和接头处的能流连续性 (1.5)，接头在 $t_0$ 的能流为 $3Z_-a^2\omega^2/8>0$，方向向右。此刻区间 $[x_0,0]$ 的左端向左送能，右端向右送能，区间内的能量正在减少。这与周期平均能流向右并不矛盾。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 题解。** 将题中的两侧复振幅代入式 (1.2)。比较位移，再比较内力并约去 $i\omega$，得到
$$
A+B=C+D,\qquad Z_-(A-B)=Z_+(C-D).
$$
用 $C=A+B-D$ 消去 $C$，得 $(Z_-+Z_+)B=(Z_--Z_+)A+2Z_+D$。由于 $Z_-+Z_+>0$，两式有且只有一个解：
$$
B=\frac{(Z_--Z_+)A+2Z_+D}{Z_-+Z_+},\qquad
C=\frac{2Z_-A+(Z_+-Z_-)D}{Z_-+Z_+}.
$$
由式 (1.5)，两侧在接头处的平均能流相等。分别代入式 (1.6)，并约去共同因子 $\omega^2/2$，可得
$$
Z_-\bigl(|A|^2-|B|^2\bigr)=Z_+\bigl(|C|^2-|D|^2\bigr).
$$
移项后，$Z_-|A|^2+Z_+|D|^2=Z_-|B|^2+Z_+|C|^2$。乘回 $\omega^2/2$，左边正是两列入射波的平均功率之和，右边是两列出射波的平均功率之和。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 题解。** 两种情形的参数乘积都是 $\varepsilon^2 K_-\rho_-$，故由定义 1.2，$\eta=\varepsilon$。命题 1.7 给出共同的极限 $T\to0$、$U(0)\to2A$；具体地，右行波的复振幅系数都是 $C=2A/(1+\varepsilon)$。

第一种情形下，右杆的 $K_+/\rho_+$ 与左杆相同，所以 $k_+=k_-$。由式 (1.3)，每个固定 $x>0$ 处都有
$$
U(x)=\frac{2A}{1+\varepsilon}e^{ik_-x}
\longrightarrow 2A e^{ik_-x}.
$$
第二种情形下，$c_+=\varepsilon c_-$、$k_+=k_-/\varepsilon$，所以
$$
U(x)=\frac{2A}{1+\varepsilon}e^{ik_-x/\varepsilon}.
$$
固定 $x>0$，取 $\varepsilon_n=k_-x/(2\pi n)$ 及 $\widetilde\varepsilon_n=k_-x/((2n+1)\pi)$。当 $n$ 足够大，两列参数都在 $(0,1)$ 中且趋于零。第一列的指数因子始终为 $1$，第二列始终为 $-1$，相应的 $U(x)$ 分别趋于 $2A$ 和 $-2A$。因为 $A\ne0$，这两个值不同，故第二种情形在任何固定 $x>0$ 处都没有极限。

</div>
