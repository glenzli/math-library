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

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 这里 $|\alpha|^2=5$、$|\beta|^2=4$，满足 $|\alpha|^2-|\beta|^2=1$。由 (2.5)，
$$
\mathcal S=\frac1{2-i}\begin{pmatrix}-2&1\\1&2\end{pmatrix}.
$$
单侧透射率为 $|1/(2-i)|^2=1/5$，反射率为 $|-2/(2-i)|^2=4/5$。两侧同时以振幅 $1$ 入射时，矩阵给出 $A_-=-1/(2-i)$、$B_+=3/(2-i)$。以 $k$ 为单位，两侧向外流分别为 $1/5$、$9/5$，总和为 $2$，与全部入射流相等。单看右侧出射大于一份入射并非增益，因为右出射叠加了来自两个输入的贡献。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 若 $\psi_{\rm L}$ 是原势的单位左入射解，则 $e^{ik\ell}\psi_{\rm L}(x-\ell)$ 解平移后的方程。左侧的入射项仍为 $e^{ikx}$，反射项变为 $e^{2ik\ell}r_{\rm L}e^{-ikx}$；右侧的透射项仍为 $t e^{ikx}$。右入射则用 $e^{-ik\ell}\psi_{\rm R}(x-\ell)$，入射归一后反射项变为 $e^{-2ik\ell}r_{\rm R}e^{ikx}$，左侧的透射不变。因此
$$
t_{\ell}=t,\qquad
r_{{\rm L},\ell}=e^{2ik\ell}r_{\rm L},\qquad
r_{{\rm R},\ell}=e^{-2ik\ell}r_{\rm R}.
$$
这些相位是在始终使用同一个全局原点的平面波基时得到的。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** $k=1,V_0=2$ 时 $\chi=-1$，故 $F_\chi(L)=\sinh(\ln3)=(3-1/3)/2=4/3$。式 (2.6) 给出 $T=1/(1+16/9)=9/25$。令 $V_0\downarrow1$，则 $\kappa=\sqrt{V_0-1}\downarrow0$，$\sinh(\kappa L)/\kappa\to L$。所以 $T\to1/(1+(\ln3)^2/4)$。

在阈值 $V_0=1$，势内方程是 $\psi''=0$，故端点矩阵等于 $\begin{pmatrix}1&L\\0&1\end{pmatrix}$。取第二个左侧振幅基向量 $(0,1)^\top$ 所对应的端点数据 $(1,-i)^\top$，传播后为 $(1-iL,-i)^\top$，右侧左行振幅为 $e^{iL}(1-iL/2)$。它的模平方是 $1+L^2/4$；取倒数正好核对了极限。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 两段势之间是自由区。在固定全局基 $(e^{ikx},e^{-ikx})$ 中，整段自由区的系数相同，故第一段的右振幅是第二段的左振幅。总矩阵因此是 $M_\ell M$，不是把两组反射强度相加。

对原势的任意解作平移 $x\mapsto x-\ell$，其两侧系数都乘以 $D_\ell=\operatorname{diag}(e^{-ik\ell},e^{ik\ell})$。由定义 (2.3)，$M_\ell=D_\ell M D_\ell^{-1}$，所以它的左上元素仍为 $\alpha$、左下元素为 $e^{2ik\ell}\beta$。总矩阵的左下元素为
$$
\beta_{\rm tot}=\beta\bigl(e^{2ik\ell}\alpha+\overline\alpha\bigr).
$$
定理 2.2 说明完全透射等价于 $\beta_{\rm tot}=0$。因题设 $\beta\ne0$ 且 $\alpha\ne0$，这等价于 $e^{2ik\ell}=-\overline\alpha/\alpha$。写 $\alpha=|\alpha|e^{i\theta}$，可以表示成 $2k\ell+2\theta\equiv\pi\pmod{2\pi}$，并且只选满足 $\ell>L$ 的解。这是在同一波数下振幅的相干抵消，并不表示每一段单独没有反射。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 由势的偶对称性，$\psi_{\rm L}(-x)$ 满足同一个方程。它在右侧含单位左行入射 $e^{-ikx}$ 和右行反射 $r_{\rm L}e^{ikx}$，在左侧只含透射 $t e^{-ikx}$。由散射解的唯一性，这就是右入射解，所以 $r_{\rm R}=r_{\rm L}$。按式 (2.5) 的两种反射系数，$-\beta=\overline\beta$，即 $\beta$ 纯虚。由 $t=1/\overline\alpha\ne0$，$r_{\rm L}/t=-\beta$ 也是纯虚；非零时相对相位是 $\pi/2$ 或 $-\pi/2$，为零时没有反射相位可读。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 左振幅 $(A_+,A_-)$ 给出接点值和左导数 $(A_++A_-,ik(A_+-A_-))$。右导数是在左导数上加 $\lambda(A_++A_-)$。按右端自由波的系数恢复公式，两侧振幅的关系为
$$
G(0;k)^{-1}J_\lambda G(0;k)=
\begin{pmatrix}
1+\lambda/(2ik)&\lambda/(2ik)\\
-\lambda/(2ik)&1-\lambda/(2ik)
\end{pmatrix}.
$$
行列式是 $(1+\lambda/(2ik))(1-\lambda/(2ik))+(\lambda/(2ik))^2=1$。因 $\lambda/(2ik)$ 纯虚，上右元素是下左元素的共轭，下右元素是上左元素的共轭，正合定理 2.2。故 $t=1/(1-\lambda/(2ik))$，$r_{\rm L}=(\lambda/(2ik))/(1-\lambda/(2ik))$，化简即得 $2ik/(2ik-\lambda)$、$\lambda/(2ik-\lambda)$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 由定理 3.3，$\kappa=2$、$E=-4$，归一化解为 $\sqrt2\,e^{-2|x|}$。平方模在两侧相同，故尾部概率为
$$
\Pr(|x|>a)=4\int_a^\infty e^{-4x}\,dx=e^{-4a}.
$$
期望为 $4\int_0^\infty x e^{-4x}\,dx$。分部积分的端点项 $xe^{-4x}$ 在零点和无穷远均为零，所余积分给出 $1/4$。能量越低的这个束缚态，相比 $\lambda=-2$ 的例子，具有更短的指数衰减长度。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 势关于原点偶对称，每个匹配解都可分成仍满足匹配条件的偶部分和奇部分，故可分别检查。$E\ge0$ 时两条外半线不能有非零平方可积自由解；若外侧为零，则端点值和导数都为零，连续及跳跃公式给出内侧也同样为零，故无非零束缚态。取 $E=-\kappa^2<0$，令右外侧为 $C e^{-\kappa(x-a)}$。

偶态内侧取 $B\cosh(\kappa x)$；在 $a$ 处连续要求 $C=B\cosh(\kappa a)$。导数跳跃为 $-\kappa C-B\kappa\sinh(\kappa a)=-\gamma C$。对非零解，$C\ne0$，所以
$$
\gamma=\kappa(1+\tanh(\kappa a))=\frac{2\kappa}{1+e^{-2\kappa a}}.
$$
右侧严格递增，从 $0$ 增至无穷大；每个 $\gamma>0$ 恰给一个偶态能量。奇态内侧改用 $B\sinh(\kappa x)$，连续给 $C=B\sinh(\kappa a)$，跳跃给 $-\kappa C-B\kappa\cosh(\kappa a)=-\gamma C$，于是
$$
\gamma=\kappa(1+\coth(\kappa a))=\frac{2\kappa}{1-e^{-2\kappa a}}.
$$
此函数在 $\kappa\downarrow0$ 时趋于 $1/a$，而在无穷远趋于无穷大。对 $\kappa>0$，导数符号等于 $1-(1+2\kappa a)e^{-2\kappa a}$ 的符号；由 $e^u>1+u$ 对 $u>0$，严格为正。因此 $\gamma>1/a$ 时恰有一个奇态能量，$\gamma\le1/a$ 时没有奇态束缚能量。按各自奇偶性向左延拓后，左接点的跳跃也满足同一规则，因而这些条件既必要又充分。在同一 $\kappa>0$，奇态所需 $\gamma$ 严格较大，两种能量不会重合。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** 对固定 $\lambda\ne0$，$T=4k^2/(4k^2+\lambda^2)$ 在 $k\downarrow0$ 时趋于 $0$，再让 $\lambda$ 从非零值趋于 $0$，结果仍为 $0$。对固定 $k>0$，先让 $\lambda\to0$，则 $T\to1$；再让 $k\downarrow0$，结果为 $1$。若沿 $\lambda=\mu k$ 接近原点，则
$$
T=\frac4{4+\mu^2}
$$
与 $k$ 无关，取不同斜率会得到不同极限值。因此没有唯一的联合极限。这不是在 $k=0$ 代一条非零入射波，而是在讨论正波数上的流量比怎样接近阈值。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 令 $\chi_\epsilon=k^2-V_\epsilon$。若 $V_\epsilon=\lambda/\epsilon$，则 $\chi_\epsilon\epsilon^2=k^2\epsilon^2-\lambda\epsilon\to0$，由命题 3.5 中的同一幂级数，$F_{\chi_\epsilon}(\epsilon)/\epsilon\to1$。代入 (2.6)，$V_\epsilon F_{\chi_\epsilon}(\epsilon)\to\lambda$，所以 $T\to4k^2/(4k^2+\lambda^2)$。移动矩形层的起点不改变透射振幅，故这一计算适用于以原点对称的层。

若 $V_\epsilon$ 一直有界，$\chi_\epsilon$ 也有界，则 $C_{\chi_\epsilon}(\epsilon)\to1$、$F_{\chi_\epsilon}(\epsilon)\to0$、$\chi_\epsilon F_{\chi_\epsilon}(\epsilon)\to0$，所以端点矩阵趋于单位阵。式 (2.6) 给出 $T\to1$。在固定高度的极限，没有留下导数跳跃；而固定积分的极限在 $\lambda\ne0$ 时仍有接点散射，即使层厚已经趋于零。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**解 4.1。** 取 $u_{\rm e}(x)=\cos(kx)$、$u_{\rm o}(x)=\sin(kx)/k$。在右侧自由区，第一份解的两个系数都是 $1/2$，第二份解的右行系数是 $1/(2ik)$、左行系数是 $-1/(2ik)$。也即把各自的端点值与导数代入（4.4）时，第一份分式等于 $e^{2ikR}$，第二份等于 $-e^{2ikR}$，与前面的系数比一致。消去公共因子后 $s_{\rm e}=1,s_{\rm o}=-1$；按（4.2），$\delta_{\rm e},\delta_{\rm o}$ 都可取 $0$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**解 4.2。** 两相移之和为零、之差为 $\pi/3$，所以 $t=\cos(\pi/3)=1/2$，$r=i\sin(\pi/3)=i\sqrt3/2$，透射和反射率分别为 $1/4,3/4$。两个相移都加 $\gamma$ 后，差值不变，和加上 $2\gamma$，故 $r,t$ 同时乘 $e^{2i\gamma}$。两振幅的模和模的平方不变，公共相位却可能变化。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**解 4.3。** 原势左入射解 $\psi_{\rm L}$ 在左边为 $e^{ikx}+r e^{-ikx}$、右边为 $t e^{ikx}$。平移后取 $\psi_{\rm L}^{[d]}(x)=e^{ikd}\psi_{\rm L}(x-d)$，它仍解新方程，且入射系数归一为 $1$。新左反射系数为 $e^{2ikd}r$，透射系数为 $t$。原右入射解在右边为 $e^{-ikx}+r e^{ikx}$、左边为 $t e^{-ikx}$；平移后取 $e^{-ikd}\psi_{\rm R}(x-d)$，得新右反射系数 $e^{-2ikd}r$、透射仍为 $t$。两反射相位基于原坐标原点，不再以势的对称中心为参考，所以一般不同。两反射率保持相等。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**解 4.4。** 奇解在原点取零，按第三章匹配，导数跳跃为 $\lambda u(0)=0$。自由奇解 $\sin(kx)$ 满足全部条件，所以 $s_{\rm o}=-1$。偶解在原点两侧的导数互为相反数，故 $2u'(0^+)=\lambda u(0)$。写 $u(x)=B_+e^{ikx}+B_-e^{-ikx}$（$x>0$），端点条件为 $2ik(B_+-B_-)=\lambda(B_++B_-)$，给出
$$
s_{\rm e}=\frac{B_+}{B_-}=\frac{2ik+\lambda}{2ik-\lambda}.
$$
由 $s_{\rm e}=r+t,s_{\rm o}=r-t$ 反解，
$$
r=\frac{\lambda}{2ik-\lambda},\qquad t=\frac{2ik}{2ik-\lambda},
$$
与第三章一致。只有偶通道会改动，所以无需分别再做两次单边入射匹配。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**解 4.5。** 若偶解端点值为零、奇解端点导数为零，则式（4.4）给 $s_{\rm e}=-e^{-2ikR}$、$s_{\rm o}=e^{-2ikR}$，从而 $r=0,t=-e^{-2ikR}$。反过来若偶解导数为零、奇解值为零，则 $s_{\rm e}=e^{-2ikR}$、$s_{\rm o}=-e^{-2ikR}$，故仍 $r=0$，但 $t=e^{-2ikR}$。在每种情形中，若同一个解在端点的值与导数都零便违背初值唯一性，所以没有 $0/0$ 的歧义。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**解 5.1。** $k=0$ 时方程是 $\psi''=0$，由 $-R$ 到 $R$ 传播得到
$$
P(0)=\begin{pmatrix}1&2R\\0&1\end{pmatrix}.
$$
归一化的有界解 $\psi=1$ 在全线不平方可积。由 $A=1$ 代入（5.2），得到 $t(0+)=1$、$r_{\rm L}(0+)=r_{\rm R}(0+)=0$。任意 $k>0$ 仅从左边入射时，自由右行波 $e^{ikx}$ 直接满足两侧匹配，右入射亦然，所以这些振幅在正能量下已等于上述值。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**解 5.2。** 可平移区间至 $[-L/2,L/2]$，平移不影响透射振幅。零能量时区间内 $\psi''=U\psi$，由左端初值 $(1,0)$ 出发，按距左端的坐标 $s$ 写出 $\psi=\cosh(\sqrt U\,s)$，故 $c_0=\sqrt U\,\sinh(\sqrt U L)>0$。定理 5.4 给
$$
\lim_{k\downarrow0}\frac{|t(k)|^2}{k^2}
=\frac{4}{U\sinh^2(\sqrt U L)} .
$$
对每个固定 $U>0$，先令 $k\downarrow0$ 得透射率零，所以再令 $U\downarrow0$ 仍为零。对每个固定 $k>0$，先令 $U\downarrow0$，第二章式（2.6）给透射率趋于一；随后让 $k$ 趋零，结果仍为一。两重极限不交换，这也从上面 $k^2$ 系数在 $U\downarrow0$ 发散看出一点端倪。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**解 5.3。** 把势阱中心放在零点。从左端以 $(1,0)$ 出发的零能量内解为 $\cos(\gamma s)$，其中 $s$ 为距左端的距离；右端给 $a_0=\cos(\gamma L)$、$c_0=-\gamma\sin(\gamma L)$。因 $\gamma L>0$，阈值共振恰在 $\gamma L=m\pi$（$m=1,2,\ldots$）。此时 $A=a_0=(-1)^m$，由（5.2）得 $t(0+)=(-1)^m$，相邻共振的振幅符号交替，但透射率极限在每次共振都为一。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**解 5.4。** 在 $[0,1]$ 上 $w'=6x(1-x)\ge0$，且 $w(0)=1,w(1)=2$，所以 $w$ 正且有界，并且两端的一阶导数接到常数段都是零。$w$ 是全线 $C^1$、各段 $C^2$ 函数，$V=w''/w$ 在内段有界且有有限单侧极限，外部为零，满足第二章的有限程条件。按构造 $-\psi''+V\psi=0$ 有解 $\psi=w$，在两端分别是 $1,2$，所以有阈值共振且 $A=2$。用包住整个势区的任意 $[-R,R]$（$R\ge1$），两端常数不改变。式（5.2）给
$$
t(0+)=4/5,\qquad r_{\rm L}(0+)=-3/5,\qquad r_{\rm R}(0+)=3/5 .
$$
两侧反射率都是 $9/25$，透射率为 $16/25$。这里有阈值共振却没有全透；要决定透射率，还需要知道两端常数的比例。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**解 5.5。** 若存在非零有界复解，其非零的实部或虚部也会给出一份有界实解 $w$，因为方程系数实。取有限区间 $[-R,R]$ 包住支撑，外侧有界解恒定，故 $w'(-R)=w'(R)=0$。乘 $w$ 后积分并分部积分，段间项由 $w,w'$ 连续相消，两端项则由端点导数为零而消失。因此
$$
0=\int_{-R}^R (|w'|^2+Vw^2)\,dx .
$$
两项都非负，故 $w'=0$，$w$ 在区间乃至全线上恒定。由于 $V$ 在正测度集合上为正，第二项为零迫使该常数也为零，与非零解矛盾。结论需要 $V$ 不只是某个孤立点取正；作为有限程普通势，它在方程中按各连续段起作用。

</div>
