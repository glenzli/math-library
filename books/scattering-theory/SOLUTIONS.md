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

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 写 $v=x-2t\xi$。当 $|t|\ge R/\delta$ 且 $t\ne0$，支撑上有 $|v|\ge\delta|t|$、$v'=-2t$。一次分部积分把振幅换成 $-(a/(iv))'$，故积分模不超过
$$
\frac1{|t|}\left(\frac{\|a'\|_1}{\delta}+\frac{2\|a\|_1}{\delta^2}\right).
$$
再做一次，忽略模为 $1$ 的常数后，振幅为 $\big((a/v)'/v\big)'=a''/v^2-3v'a'/v^3+3(v')^2a/v^4$，因此有界
$$
\frac1{|t|^2}\left(\frac{\|a''\|_1}{\delta^2}
+\frac{6\|a'\|_1}{\delta^3}+\frac{12\|a\|_1}{\delta^4}\right).
$$
$a$ 是光滑紧支撑函数，积分边界项均为零。尤其第二份界对足够大的正、负时间都可积。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 归一化傅里叶变换使 $\widehat f(\xi)=e^{-\xi^2/2}$。将乘子 $e^{-it\xi^2}$ 乘进去再做高斯积分，得到
$$
(e^{-itH_0}f)(x)=(1+2it)^{-1/2}
  \exp\!\left(-\frac{x^2}{2(1+2it)}\right),\qquad
|(e^{-itH_0}f)(x)|^2=\frac{e^{-x^2/(1+4t^2)}}{\sqrt{1+4t^2}}.
$$
平方根取从 $t=0$ 的 $1$ 连续延伸的分支。乘以 $|V(x)|^2$ 后积分，支撑区上指数一致趋于 $1$，于是
$\|V e^{-itH_0}f\|_2\sim \|V\|_2/\sqrt{2|t|}$，其时间绝对积分发散。Cook 的绝对积分条件只是充分条件；定理 6.2 在另一稠密类上先证收敛，再用幺正的统一界扩张到全空间，所以也已包括这个高斯向量。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 由 $W_\pm^*W_\pm=I$，$P_\pm$ 自伴且 $P_\pm^2=P_\pm$，值域正是 $W_\pm$ 的值域；特别地，这个值域闭合。由 (6.3) 及其伴随版本 $W_\pm^*e^{-isH}=e^{-isH_0}W_\pm^*$，$P_\pm e^{-isH}=e^{-isH}P_\pm$。又
$$
\mathbf S^*\mathbf S=W_-^*P_+W_-,
\qquad \|\mathbf S f\|^2=\|P_+W_-f\|^2.
$$
投影的范数保持恰要求被投向量已在投影值域中，所以等号当且仅当 $W_-f\in\operatorname{Ran}W_+$。若值域相等，对两个方向都能用这一论证，得到 $\mathbf S^*\mathbf S=\mathbf S\mathbf S^*=I$。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 由 $U(0)=I$ 与导数积分，按两个方向分别有
$$
W_+f-f=i\int_0^\infty e^{itH}V e^{-itH_0}f\,dt,\qquad
W_-f-f=-i\int_0^\infty e^{-itH}V e^{itH_0}f\,dt .
$$
在此测试类里两式都按 $L^2$ 范数绝对积分；负号来自把负向时间的积分改作正时间变量。与有限的 $\pm T$ 时刻相比，误差至多为 $\int_T^\infty B t^{-2}\,dt=B/T$。这个界随 $f$ 的频域支撑和光滑性而变，没有声称在全单位球上有同一收敛速度。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 因 $H,H_0$ 的系数为实，且 $K$ 把乘数 $i$ 变为 $-i$，$K e^{itH}K=e^{-itH}$，$K e^{-itH_0}K=e^{itH_0}$。于是 $K U(t)K=U(-t)$，取强极限得 $K W_+K=W_-$，也有 $K W_-K=W_+$。共轭保持取伴随的对应关系，所以
$$
K\mathbf S K=(KW_+K)^*(KW_-K)=W_-^*W_+=\mathbf S^*.
$$
这只给出一项时间反演对称，不给出 $\mathbf S^*\mathbf S=I$。例如把波算子的代数部分抽成两个等距嵌入 $w_+,w_-:\mathbb C\to\mathbb C^2$，由 $w_\pm z=(z,\pm iz)/\sqrt2$ 定义，它们在共轭下互换，但值域正交，$w_+^*w_-=0$。这个代数例不声称是真实短程散射；它说明单靠所列对称和等距关系不能推出幺正性。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 除原点之外 $G_k''=-k^2G_k$。在原点有 $G_k'(0+)=-1/2$、$G_k'(0-)=1/2$，连续函数的二阶分布导数因此含 $-\delta_0$；取 $-\partial_x^2-k^2$ 得 $\delta_0$。$-(i/2k)e^{-ik|x|}$ 是 $G_k$ 的共轭，实系数的分布方程仍成立。但在 $x>0$ 它含 $e^{-ikx}$，向左向原点传播；在 $x<0$ 含 $e^{ikx}$，向右向原点传播。因此它是入射核，并非给两侧都向外传播的边界条件所用的核。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** $\nu=|v|L$，故 $\rho=|v|L/(2k)$。透射首阶增量是 $-ivL/(2k)$，反射首阶是
$$
-\frac{iv}{2k}\int_0^L e^{2iky}\,dy
=-\frac{v(e^{2ikL}-1)}{4k^2}.
$$
取 $L=\pi,k=1,v=1/4$，则 $\rho=\pi/8<1$，且 $kL=\pi$，首阶反射恰为零。可是第二章的精确完全透射条件要求 $\sqrt{k^2-v}\,L=\sqrt3\,\pi/2$ 为正整数倍 $\pi$，此处不成立，所以精确反射非零。余项虽小，却不是恒等于零。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 两段有相同长度而符号相反，$\int V=0$，故 $t$ 的首阶增量为零。写 $w=e^{2ik}$，则
$$
\int e^{2iky}V(y)\,dy=\frac{a}{2ik}\big((w-1)-(w^2-w)\big)
=-\frac{a(w-1)^2}{2ik}.
$$
因此反射首阶是 $a(w-1)^2/(4k^2)$。固定 $k$ 且 $w\ne1$ 时，这个关于 $a$ 的一次系数非零，而 $\rho=|a|/k$ 使余项为 $O(a^2)$。所以这类势虽不改变透射的一次项，却确实产生反射的一次项。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 记原右入射解在右端是 $e^{-ikx}+r_{\mathrm R}e^{ikx}$，在左端是 $t e^{-ikx}$。平移后选 $\psi_{\mathrm R,a}(x)=e^{-ika}\psi_{\mathrm R}(x-a)$，右端入射系数重新成为 $1$。展开得右端反射系数 $e^{-2ika}r_{\mathrm R}$，左端透射系数仍为 $t$。左入射时的因子是 $e^{2ika}$，恰相反；两种反射率均不变。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 对光滑度足够的紧支撑势分部积分，或用 $W^{1,1}$ 的弱导数公式，得
$$
|r_{\mathrm L}(k)|\le \frac{\|V'\|_1}{4k^2}+\frac{\rho^2}{1-\rho},
\qquad \rho=\frac{\|V\|_1}{2k}<1 .
$$
当 $k\to\infty$，右端是 $O(k^{-2})$，故 $1-|t|^2=|r_{\mathrm L}|^2=O(k^{-4})$。只从 $t=1+O(k^{-1})$ 展开模平方只能推出 $1-|t|^2=O(k^{-1})$；若再用首阶纯虚，可以改善到 $O(k^{-2})$，但还不足以直接得到这里的四次衰减。这里的强结论是由小反射和流量守恒一起给出的。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**解。** 自由方程给 $f_+(x,k)=e^{ikx}$、$f_-(x,k)=e^{-ikx}$，所以 $W=ik-(-ik)=2ik$，$t(k)=1$。代入预解核，
$$
-\frac{e^{-ikx_<}e^{ikx_>}}{2ik}=\frac{i}{2k}e^{ik|x-y|}.
$$
系数及符号都与第七章一致。核的右导数减左导数等于 $-1$，正是 $-d^2/dx^2$ 所需的单位源。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**解。** 对任意 $u\in H^2$，$\langle Hu,u\rangle=\|u'\|_2^2+\int V|u|^2\ge0$。若有负本征值 $E$ 与非零本征向量，左边又等于 $E\|u\|_2^2<0$，矛盾。由命题 8.1，上半平面没有 Wronskian 零点。这只说明没有两端衰减的负能量束缚态；在正能量处仍然可以发生反射，例如正矩形势垒。流量守恒给的是透射与反射的合计，不是其中一项必须为零。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**解。** 令负能量为 $-\kappa^2$，则 $0<\kappa<\sqrt{V_0}$：严格下界 $E>-V_0$ 由 $\langle(H+V_0)u,u\rangle\ge\|u'\|_2^2>0$ 对非零本征函数成立。势为偶且一维束缚特征空间简单，反射变换在该空间的特征值只能是 $+1$ 或 $-1$，故可分偶、奇两种。令 $q=\sqrt{V_0-\kappa^2}$，势阱内分别为 $\cos(qx)$ 和 $\sin(qx)$ 的常数倍。右外侧的衰减指数在 $R$ 处满足 $u'(R)=-\kappa u(R)$，匹配给
$$
q\tan(qR)=\kappa\quad\text{（偶）},\qquad
-q\cot(qR)=\kappa\quad\text{（奇）}.
$$
这里 $0<qR<\pi/2$，所用的除法没有零分母，奇式左边为负，没有解。偶式左边随 $\kappa$ 严格递减（$q$ 下降，而 $q\tan(qR)$ 对正 $q$ 严格上升），起初为正，末端趋于零；右边严格从零上升。两者恰交一次，接上右侧衰减指数并作偶延拓便得唯一束缚态。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**解。** 平移后的规定外行值要求
$$
f_+^a(x,k)=e^{ika}f_+(x-a,k),\qquad
f_-^a(x,k)=e^{-ika}f_-(x-a,k).
$$
例如在右外侧，第一式还原 $e^{ikx}$，第二式在左外侧还原 $e^{-ikx}$。Wronskian 是两因子的双线性式，两个常数相消，且原 Wronskian 与位置无关，所以 $W_a(k)=W(k)$。代核得到 $\mathcal R_a(x,y;k)=\mathcal R(x-a,y-a;k)$。束缚态零点及透射分母因此不变，这也符合平移是 $L^2$ 上幺正变换的事实。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**解。** 对 $z$ 在预解集，有 $(H-z)\psi=(E_0-z)\psi$，故 $R_H(z)\psi=(E_0-z)^{-1}\psi$。既然 $\|\psi\|_2=1$，就有 $\|R_H(z)\|\ge1/|E_0-z|$。以 $z-E_0$ 乘束缚态方向的预解值，得到 $-\psi$，所以对该归一化本征方向的留数是负的单位投影。这是 $H-z$ 的符号约定，而不是谱质量本身为负。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**解。** Fourier 空间中 $H_0$ 是乘 $\xi^2$，故对 Borel 集 $B$，谱投影乘 $\mathbf1_{\{\xi^2\in B\}}$，而 $\mu_f(B)=\int_{\{\xi^2\in B\}}|\widehat f(\xi)|^2\,d\xi$。将 $\xi\ge0$ 与 $\xi\le0$ 分别代入 $\lambda=\xi^2$，得到
$$
\mu_f(B)=\int_{B\cap(0,\infty)}
\frac{|\widehat f(\sqrt\lambda)|^2+|\widehat f(-\sqrt\lambda)|^2}{2\sqrt\lambda}\,d\lambda .
$$
单点 $\xi=0$ Lebesgue 测度零，没有额外原子。两个分支各贡献 Jacobian $1/(2\sqrt\lambda)$，正好和出射核公式一致。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**解。** 取 $\chi\in C_c^\infty((-1,1))$ 且 $\|\chi\|_2=1$，令 $a_n=R+2n$、
$$
g_n(x)=n^{-1/2}\chi((x-a_n)/n)e^{ikx}.
$$
支持在 $x>R$，故 $Vg_n=0$，变量替换给 $\|g_n\|_2=1$。直接求导，未被 $-k^2$ 抵消的两项的 $L^2$ 范数至多为 $n^{-2}\|\chi''\|_2+2k n^{-1}\|\chi'\|_2$，趋于零。若 $k^2$ 在预解集，作用于这份残差的有界逆 $R_H(k^2)$ 会迫使 $\|g_n\|_2\to0$，矛盾。因此所有 $k^2\ge0$ 都在谱中；处在谱中不等于存在平方可积本征向量。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**解。** 把 $f=-g''+(V-k_0^2)g$ 代入 $\int f_\pm f$，将 $-g''$ 两次分部积分搬到 Jost 解上；$g$ 紧支撑所以没有端点项，Jost 解的一阶导数局部绝对连续使积分合法。得到
$$
\int [-\partial_y^2f_\pm(y,k_0)+(V(y)-k_0^2)f_\pm(y,k_0)]g(y)\,dy=0.
$$
因此针对这一个输入，两份读数都为零，密度的连续代表在 $\lambda_0$ 也为零。谱密度是输入相关的；甚至改变一个能量点上的密度值也不改变谱测度。因此不能推断全算子在该能量无谱，习题 9.2 已给出相反的结果。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**解。** $E_H(B)\psi=\mathbf1_{\{E_0\in B\}}\psi$，且 $\langle E_H(B)g,\psi\rangle=0$（投影自伴并保持 $\psi$ 的张成空间）。因此交叉项都为零，得到 $\mu_f=|c|^2\delta_{E_0}+\mu_g$。在束缚态方向，预解贡献记成 $|c|^2/(E_0-z)$，它作为 $z$ 的函数留数为 $-|c|^2$。但取 $z=\lambda+i\eta$ 的虚部除以 $\pi$ 得的是正的 $|c|^2 P_\eta(\lambda-E_0)$，测度极限是正原子。这正是负留数与正谱质量可以同时成立的原因。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**解。** $f_+(-x,k)$ 因势偶而满足同一个齐次方程；在 $x\le-R$ 它是 $e^{-ikx}$，与 $f_-$ 的初值条件一致，由唯一性得等式。令输入为 $f$，则 $F_-(k;f)=\int f_+(s,k)f(-s)\,ds$。若 $f$ 偶，这等于 $F_+$；若 $f$ 奇，这等于 $-F_+$。两种情形的密度均化为 $2k|F_+(k;f)|^2/(\pi|W(k)|^2)$。符号只区别左右通道的相位关系，平方和会消去这个符号。

</div>


## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解。** 用 $T=\tanh(ax)$ 代换，$\int_{\mathbb R}\operatorname{sech}^2(ax)\,dx=2/a$，故取 $\phi(x)=\sqrt{a/2}\operatorname{sech}(ax)$。又
$$
\int_{\mathbb R}\operatorname{sech}^4(ax)\,dx
=\frac1a\int_{-1}^1(1-T^2)\,dT=\frac4{3a}.
$$
所以势能期望为 $-2a^2(a/2)4/(3a)=-4a^2/3$。动能期望由分部积分等于 $\|\phi'\|_2^2$；导数平方含 $\operatorname{sech}^2(ax)\tanh^2(ax)$，其全线积分是 $a^{-1}\int_{-1}^1T^2\,dT=2/(3a)$。再乘导数系数平方 $a^3/2$，得动能 $a^2/3$。两者相加是 $-a^2$。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解。** 将朝右的解除以右端系数，将朝左的解除以左端系数，得到
$$
f_+(x,k)=\frac{a\tanh(ax)-ik}{a-ik}e^{ikx},\qquad
f_-(x,k)=\frac{a\tanh(ax)+ik}{-a+ik}e^{-ikx}.
$$
对实 $k>0$ 在右端代入指数的渐近式，按 $W(f_-,f_+)=f_- f_+'-f_-' f_+$ 算得 $W(k)=2ik(k-ia)/(k+ia)$；两边关于 $k$ 都是有理与整函数表达式的组合，故同一个恒等式继续适用于这些分母不为零的复 $k$。对它求导，$W'(ia)=2i(ia)/(2ia)=i$。另一方面，在 $k=ia$ 时，借助 $1\pm\tanh(ax)=e^{\pm ax}\operatorname{sech}(ax)$，两个 $f_\pm$ 都化为 $\operatorname{sech}(ax)/2$，所以
$2ia\int f_-(x,ia)f_+(x,ia)\,dx=2ia\,(1/4)(2/a)=i$。这直接检查了极点附近的两个归一化计算。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解。** $A^\dagger x=-1+ax\tanh(ax)$，因 $H_0x=0$ 它满足 $H_1(A^\dagger x)=0$。它在零点的值为 $-1$，而 $A^\dagger1=a\tanh(ax)$ 在零点为零、导数为 $a^2\ne0$，故两者独立。第一个有界，第二个在两端按 $a|x|-1+o(1)$ 增长；任何含第二个解非零系数的线性组合都无界。因此有界零能量解恰是 $a\tanh(ax)$ 的倍数。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解。** 平移后的解可取 $e^{ikx_0}\psi_k(x-x_0)$，额外的常因子保证左端 $e^{ikx}$ 的系数仍为一。右端渐近式立刻变回 $t(k)e^{ikx}$，故透射不变、反射仍为零。若原解在左端是 $e^{ikx}+r(k)e^{-ikx}+o(1)$，同一操作给 $e^{ikx}+e^{2ikx_0}r(k)e^{-ikx}+o(1)$。位移只给反射振幅乘一个模为一的因子。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解。** 由于 $k>0$，$k+ia$ 的主幅角是 $\arctan(a/k)$，$k-ia$ 的则为其相反数。因此连续相位可取 $2\arctan(a/k)$，导数为 $-2a/(k^2+a^2)$。在高波数端相位趋零，在 $k\downarrow0$ 时趋于 $\pi$。它记录的是透射复振幅的转角；因分子、分母模相同，转角不改变模平方。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解。** $p_1=aT-ik$。递推给
$$
p_2(T,k)=(2aT-ik)(aT-ik)-a^2(1-T^2)
        =3a^2T^2-3iakT-k^2-a^2 .
$$
在 $T=\pm1$ 时，第一个表达式中的导数项为零，所以 $p_2(\pm1,k)=(\pm2a-ik)(\pm a-ik)$。相除得 $t_2=(k+ia)(k+2ia)/((k-ia)(k-2ia))$。将 $k$ 置零，$p_2(1,0)=2a^2$，故右端归一化后是 $(3\tanh^2(ax)-1)/2$。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解。** 能量 $-4a^2$ 的基态为 $\sqrt{3a/4}\operatorname{sech}^2(ax)$，归一化用 $\int\operatorname{sech}^4(ax)\,dx=4/(3a)$。能量 $-a^2$ 的一阶提升为
$$
A_2^\dagger\operatorname{sech}(ax)=3a\tanh(ax)\operatorname{sech}(ax).
$$
由于 $\int\tanh^2(ax)\operatorname{sech}^2(ax)\,dx=2/(3a)$，归一化函数可取 $\sqrt{3a/2}\tanh(ax)\operatorname{sech}(ax)$。前者为偶，后者为奇，积在全线积分为零；也可从自伴算子的不同特征值推出正交。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解。** 令 $\phi_j=\operatorname{sech}^j(ax)$，递推 $\phi_h=A_h^\dagger\phi_{h-1}$（$h=j+1,\ldots,m$）。能量在每次升阶中保持 $E=-j^2a^2$。由 $A_hA_h^\dagger=H_{h-1}+h^2a^2$，每一步的范数满足
$$
\|\phi_h\|_2^2
=\langle(H_{h-1}+h^2a^2)\phi_{h-1},\phi_{h-1}\rangle
=a^2(h^2-j^2)\|\phi_{h-1}\|_2^2.
$$
相乘就是所求。所有因子为正，说明升阶没有把这个态消掉；若 $m=j$，没有作用任何算子，空乘积是一。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解。** 取连续实值相位 $\Theta_m(k)=2\sum_{j=1}^m\arctan(ja/k)$，无穷远趋零，$k\downarrow0$ 时它趋于 $m\pi$。这里是未折回到主值区间的连续相位。对固定 $m,a$，用 $\arctan u=u+O(u^3)$ 得
$$
\Theta_m(k)=\frac{am(m+1)}{k}+O(k^{-3}).
$$
而 $\int_{\mathbb R}[-m(m+1)a^2\operatorname{sech}^2(ax)]\,dx=-2am(m+1)$，所以首项等于 $-(2k)^{-1}\int_{\mathbb R}V_m(x)\,dx$。这条首项关系在此由精确乘积直接核对。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解。** 写 $P(T)=p_m(T,0)/(a^m m!)$。两次链式法则给
$$
\frac{d^2}{dx^2}P(T)=a^2(1-T^2)\bigl((1-T^2)P''(T)-2T P'(T)\bigr).
$$
在零能量方程里消去非零因子 $a^2(1-T^2)$（有限 $x$ 时 $|T|<1$），得到
$(1-T^2)P''-2T P'+m(m+1)P=0$。设非零多项式解的次数为 $d$，比较最高次系数给 $m(m+1)=d(d+1)$，故 $d=m$。若有两个非零多项式解，用一个标量倍数将最高次项相减，得到零或次数小于 $m$ 的解，后者不可能。所以多项式解空间只有一维（本章已经构造了一个非零解），再用 $P(1)=1$ 固定其比例。这正是 Legendre 多项式 $P_m$ 的归一化微分方程刻画。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** $f(x,k)=e^{ikx}$，故 $F(k)=1$、$G(k)=ik$。于是 $s_{\rm D}=-1$，连续归零的 $\delta_{\rm D}=0$；在零能，Jost 解是常数 $1$。它虽有界，却不满足原点 Dirichlet 条件。该常数反而满足下一章的 Neumann 阈值条件，所以不能只看零能解有界就把它算给任意一个通道。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 写 $q=\sqrt{V_0}$。零能 Jost 解在内部为 $\cosh(q(x-R_0))$，故 $F(0)=\cosh(qR_0)>0$。若有能量 $E<0$ 的 Dirichlet 束缚态，积分分部给 $E\|f\|_2^2=\int(|f'|^2+V|f|^2)\ge0$，矛盾。故没有负态或阈值态，定理 12.3 给 $\delta_{\rm D}(0+)=0$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** 设 $q_0=\sqrt{V_0}$。零能内解为 $\cos(q_0(x-R_0))$，故 $F(0)=\cos(q_0R_0)=0$，$G(0)=q_0\sin(q_0R_0)=q_0$，由（12.1）得 $F'(0)=-i/q_0$。对负能 $-\kappa^2$，任何束缚态都有 $\kappa^2<V_0$：若 $\kappa^2\ge V_0$，能量式连同 $\int|f'|^2>0$ 矛盾。写 $q=\sqrt{V_0-\kappa^2}$，在势区 $u(x)$ 为 $\sin(qx)$ 的非零倍数，外侧是衰减指数。匹配给 $q\cot(qR_0)=-\kappa$，但 $0<qR_0<\pi/2$，左端为正，故无解。因此 $N_{\rm D}=0$、$\chi_{\rm D}=1$，相位趋于 $\pi/2$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 匹配方程仍是 $-q\cot(qR_0)=\sqrt{V_0-q^2}$，只有 $qR_0\in(\pi/2,R_0\sqrt{V_0})$ 可能。左端在此从零严格增加（导数为 $-\cot(qR_0)+qR_0\csc^2(qR_0)>0$），右端从正值严格减到零。因此恰一交点。又 $F(0)=\cos(R_0\sqrt{V_0})\ne0$，无阈值修正，所以 $\delta_{\rm D}(0+)=\pi$。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 对正实 $k$，高频归零的辐角为 $-\arctan(a/k)-\arctan(b/k)$，故相位极限为 $\pi$。而引理中 $N=1$（零点 $ia$），上半平面不含极点 $-ib$，原点阶 $m=0$，实轴满足共轭对称，故同样得到 $\delta(0+)=\pi$。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 自由解 $f=e^{ikx}$，$G=ik$、$J_{\rm N}=1$，所以 $s_{\rm N}=1$、$\delta_{\rm N}=0$。归一化函数的原点阶数为零，因为 $G$ 的零与分母抵消；自由常数 $1$ 是 Neumann 阈值态而非负束缚态。$N_{\rm N}=0,\chi_{\rm N}=1$ 代入定理正好给零。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 写 $q=\sqrt{V_0}$，零能内解是 $\cosh(q(x-R_0))$，故 $F(0)=\cosh(qR_0)>0$、$G(0)=-q\sinh(qR_0)<0$。两通道都没有阈值态，且 $V\ge0$ 的能量形式排除负态。于是 $\delta_{\rm e}(0+)=-\pi/2$、$\delta_{\rm o}(0+)=0$；故 $r(0+)=-1,t(0+)=0$。偶相位的负半项来自归一化极点，不意味着负的束缚态个数。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 负能 $-\kappa^2$ 的内部波数 $q=\sqrt{V_0-\kappa^2}$（如第十二章，必有 $0<\kappa<\sqrt{V_0}$）。Neumann 内解为 $\cos(qx)$ 的倍数，匹配给 $q\tan(qR_0)=\kappa$。当 $q$ 从零增到 $\sqrt{V_0}$ 时，$qR_0$ 从零趋向 $\pi/2$，左端严格从零增至无穷，右端严格减至零，恰一交点。零能时 $G(0)=\sqrt{V_0}\ne0$。第十二章给奇通道无负态、但有阈值态，故 $\delta_{\rm e}(0+)=\pi-\pi/2=\pi/2$、$\delta_{\rm o}(0+)=\pi/2$。两指数都为 $-1$，从而 $t(0+)=-1$。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 令 $q_0=\sqrt{V_0}$，零能内解为 $\cos(q_0(x-R_0))$，使 $F(0)=\cos\pi=-1$、$G(0)=q_0\sin\pi=0$，故有偶阈值态、无奇阈值态。负能时 $0<qR_0<\pi$；偶方程 $q\tan(qR_0)=\kappa$ 只能在 $(0,\pi/2)$ 解，左端从零严格升至无穷、右端下降，故一根。奇方程 $-q\cot(qR_0)=\kappa$ 只能在 $(\pi/2,\pi)$ 解，左端从零严格升至无穷、右端下降，故亦一根。阈值不计入其中，遂有 $\delta_{\rm e}(0+)=\pi$、$\delta_{\rm o}(0+)=\pi$，总和为 $2\pi$。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 奇相位是半整数倍 $\pi$，故 $\chi_{\rm D}=1$，$\pi N_{\rm D}+\pi/2=3\pi/2$ 给 $N_{\rm D}=1$。于是无偶阈值态，$\pi N_{\rm N}-\pi/2=3\pi/2$ 给 $N_{\rm N}=2$。两指数都为 $-1$，$t(0+)=-1$。只知道透射率为 $1$ 既看不出 $t$ 的正负，也看不出相位走了多少整圈；带归一化的连续相位才保留这部分信息。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** $a$ 实值，故 $\mathcal T(a)=-i\int aa'/\int a^2=0$，因为被积项是 $(a^2)'/2$。入射传播相位为 $-kL$，出射相位为 $kL+\pi$，得
$$
\mathcal T(A_{\rm in})=-\left\langle\frac L{2k}\right\rangle_a,\qquad
\mathcal T(A^0_{\rm out})=\left\langle\frac L{2k}\right\rangle_a.
$$
它们相差 $\langle L/k\rangle_a$，就是自由往返时间的能量平均。相对反射延迟比较的是出射信号与自由出射信号；在本题它们完全相同，所以为零。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 此处 $s(k)/(-1)=e^{i\beta E}$，相位的能量导数是常数 $\beta$，故质心公式直接给相对延迟 $\beta$。同样，$e^{i\beta E}e^{-iEt}=e^{-iE(t-\beta)}$，所以整个出射信号就是 $g^0_{\rm out}(t-\beta)$，模平方的时间质心右移 $\beta$。这里不仅质心移动，整个信号都严格平移；任意非线性能量相位则不必如此。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** $\delta'(k)=\gamma/(\gamma^2+k^2)$，故 $\tau(E)=\gamma/[\sqrt E(\gamma^2+E)]>0$。按 (14.2)，两处的往返质心差（$L_2$ 的结果减去 $L_1$ 的）为
$$
(L_2-L_1)\left\langle \frac1k\right\rangle_a .
$$
这是多出的自由往返路程的平均时间；在各处分别扣去对应的自由参考，散射引起的相对延迟相同。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** $x=x'+d$ 使原波成为 $e^{-ikd}e^{-ikx'}+s(k)e^{ikd}e^{ikx'}$。整体乘 $e^{ikd}$ 将新入射系数归一，得 $s'(k)=e^{2ikd}s(k)$，这里 $s'$ 表示新系数而非导数。若只替换它，其相位能量导数多 $d/k$，就会在往返或相对延迟中假多出 $\langle d/k\rangle_a$。完整换坐标时 $L'=L-d$ 使传播项少 $d/k$；在相对比较里，自由反射系数也同时多出 $2kd$，故自由差分一样消去这项。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** 取 $\epsilon<E_0$，换元 $E=E_0+\epsilon z$，相对延迟为
$$
\frac{\int |b(z)|^2\tau(E_0+\epsilon z)\,dz}{\int |b(z)|^2\,dz}.
$$
Taylor 展开的一阶项是 $\epsilon z\,\tau'(E_0)$，被偶权重积分为零。其余项的绝对值至多 $K\epsilon^2 z^2/2$，而 $|z|\le1$，故所求偏差至多 $K\epsilon^2/2$。这个精度变好依赖对称的能量权重，不是说任意窄频包都有二阶精度。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** $\int_0^R\sin^2(kx)\,dx=R/2-\sin(2kR)/(4k)$，乘以 $2/k$ 得 $\mathcal D_R^0=R/k-\sin(2kR)/(2k^2)$。代入 $\Theta=kR$ 的 (15.2)，两项 $R/k$ 及两项正弦恰相消，故 $\tau=0$。自由解在半线上也是一对反向平面波的叠加，局部强度有驻波起伏；只有当端点正弦偶然为零时，区间积分才与 $R/k$ 相等。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 由 $e^{-ika}+s(k)e^{ika}=0$ 得 $s(k)=-e^{-2ika}$，所以 $\delta=-ka$、$\tau=-a/k$。实际区间的站立波为 $u(x,k)=\sin(k(x-a))$。积分得
$$
\mathcal D_{[a,R]}=\frac{R-a}{k}-\frac{\sin(2k(R-a))}{2k^2}.
$$
因为 $\Theta=kR+\delta=k(R-a)$，把此量代入 $\mathcal D_{[a,R]}-R/k+\sin(2\Theta)/(2k^2)$ 即得 $-a/k$。在此恒等式中 Wronskian 的下端移到 $a$ 后仍为零；不能把不存在的 $0<x<a$ 区间算进停留量。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 在原点，$\dot u'(0)=\gamma\dot u(0)$，所以 $W(u,\dot u)(0)=u(0)\gamma\dot u(0)-\gamma u(0)\dot u(0)=0$。零势下 $u(x,k)=\sin(kx+\delta)$，代 Robin 条件给 $k\cos\delta=\gamma\sin\delta$，可选 $\delta=\arctan(k/\gamma)$（模 $\pi$）。以自由 Dirichlet 壁为参考，$\tau=\gamma/[k(\gamma^2+k^2)]$。以相同的 Robin 自由壁为参考时，这条相位曲线同时出现在待比较信号和参考信号里，差为零；边界条件不同本身就可产生不同的参考时间。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 令 $\kappa=\sqrt{V_0-k^2}>0$。内区 Dirichlet 解与 $\sinh(\kappa x)$ 成比例，所以在 $R_0$ 的对数导数是 $\kappa\coth(\kappa R_0)$。外侧为 $k\cot(kR_0+\delta)$。匹配给
$$
\tan(kR_0+\delta)=\frac{k}{\kappa}\tanh(\kappa R_0).
$$
取靠近零的相位分支，$\kappa=\sqrt{V_0}+O(k^2)$，从而
$$
\delta(k)=-\ell k+O(k^3),\qquad
\ell=R_0-\frac{\tanh(R_0\sqrt{V_0})}{\sqrt{V_0}}>0 .
$$
严格正性由 $\tanh z<z$（$z>0$）得到。相位的显式 $\arctan$ 表达在零附近奇解析，故可逐项微分，$\tau=\delta'(k)/k=-\ell/k+O(k)$，主项为负。它是相对于自由原点壁的时间读数，不是停留量变负。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 中间是自由区，直接积分站立波强度得
$$
\mathcal D_{R_2}-\mathcal D_{R_1}
=\frac{R_2-R_1}{k}
-\frac{\sin(2kR_2+2\delta)-\sin(2kR_1+2\delta)}{2k^2}.
$$
代入 (15.2) 的两项之差，线性项与端点正弦差各自抵消，故左边的相对延迟完全不变。对粗下界 $-R/k-1/(2k^2)$，$k$ 固定时 $R$ 越小界越高，故 $R_1$ 较强；带相位的较精确下界则另含观察半径处的正弦项。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1** 自由胞元把相对于左端的行波振幅换成相对于右端的振幅，分别乘 $e^{ika}$、$e^{-ika}$。因此
$$
 M=\begin{pmatrix}e^{ika}&0\\0&e^{-ika}\end{pmatrix},\qquad
 \Delta=\cos(ka),\qquad \beta=0.
$$
由 (16.2)，所有 $N$ 的透射率为 $1$。当 $ka$ 为 $\pi$ 的整数倍时，$M=\pm I$，不存在反射分量；尽管 $|U_{N-1}(\Delta)|=N$，乘上 $\beta$ 仍为零。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2** 此时 $\Delta=\operatorname{Re}\alpha=0=\cos(\pi/2)$，且 $|\beta|^2=1$，故
$$
 T_N=\frac{1}{1+\sin^2(N\pi/2)}
 =\begin{cases}1,&N\text{ even},\\[2pt]1/2,&N\text{ odd}.\end{cases}
$$
单胞 $N=1$ 有反射，偶数胞元的总转移矩阵左下角却为零。叠加的是振幅而不是单胞透射概率，多个胞元的返回波可以相消。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3** 由 $\Delta=-1$、$U_{N-1}(-1)=(-1)^{N-1}N$，左下角是 $2(-1)^{N-1}N$。所以 $T_N=(1+4N^2)^{-1}$，而 $N^2/(1+4N^2)\to1/4$。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4** $\cosh(\log2)=5/4$、$\sinh(\log2)=3/4$，故 $\xi=\log2$，(16.2) 与双曲公式给
$$
 T_N=\frac{1}{1+\sinh^2(N\log2)}=\frac{1}{\cosh^2(N\log2)}.
$$
$N=3$ 时 $\cosh(3\log2)=(8+1/8)/2=65/16$，故 $T_3=256/4225$。由 $\cosh(N\log2)=(2^N+2^{-N})/2$，得 $N^{-1}\log T_N\to-2\log2$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5** 因 $U_0(\Delta)=1$、$U_1(\Delta)=2\Delta$，有 $|\beta|^2=T_1^{-1}-1$，所以
$$
 T_2=\frac{1}{1+4\Delta^2(T_1^{-1}-1)}.
$$
若单胞有反射，则 $T_1^{-1}-1>0$。将 $T_2^{-1}$ 与 $T_1^{-1}$ 比较，知 $|\Delta|<1/2$ 时更透，等于 $1/2$ 时一样，大于 $1/2$ 时更不透。若单胞本已全透，二者都等于 $1$。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**17.1** 令 $x=ka=3\pi/4$，则 $\eta/x=1$，且 $\cos x=-\sin x$，故 $\Delta=0$。特征方程是 $\rho^2+1=0$，乘子为 $i,-i$。同时 $\lambda/(2k)=\eta/x=1$，在 (17.6) 中取 $\theta=\pi/2$，得到偶数 $N$ 的透射率 $1$、奇数 $N$ 的透射率 $1/2$。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**17.2** $\eta=\pi/2$，最低带从 $d_0$ 开始，方程是 $d_0\tan(d_0/2)=\pi/2$。代入 $d_0=\pi/2$ 成立，单调性保证唯一，所以最低带的 $x$ 区间是 $[\pi/2,\pi]$。换成波数为 $[\pi/(2a),\pi/a]$，两端能量为 $\pi^2/(4a^2)$ 和 $\pi^2/a^2$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**17.3** 在 $ka=n\pi$ 处，$F_k(a)=(-1)^nI$。点跳跃矩阵相乘时斜率增量合并，$J_\lambda^N=J_{N\lambda}$，因此
$$
 P(k)^N=(-1)^{nN}J_{N\lambda}.
$$
前面的整体符号不改变透射率，第三章的单接点结果给 $T_N=(1+N^2\lambda^2/(4k^2))^{-1}$。另一方面 $\Delta=(-1)^n$，而 $U_{N-1}(\Delta)^2=N^2$，代入 (17.6) 得同一值。合并的只是在这个波数的定态转移，不宣称原来相隔 $a$ 的接点在所有波数都可合并。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**17.4** 方程左端在任何与 $\pi$ 留正距离的区间内有界，故 $\eta\to\infty$ 时根只能趋 $\pi$。记 $s_n=\pi-d_n$，把 (17.3) 写成 $\eta=((n+1)\pi-s_n)\cot(s_n/2)$。由 $s_n\cot(s_n/2)\to2$，得 $\eta s_n\to2(n+1)\pi$。第 $n$ 条允许带能量宽度为
$$
 \frac{((n+1)\pi)^2-((n+1)\pi-s_n)^2}{a^2}
 =\frac{2(n+1)\pi s_n-s_n^2}{a^2},
$$
乘 $\eta$ 后趋 $4(n+1)^2\pi^2/a^2$，因为 $\eta s_n^2\to0$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**17.5** 由方程左端的严格增加和在零处连续，$\eta\downarrow0$ 时 $d_n\downarrow0$。若 $n=0$，$(0+d_0)\tan(d_0/2)\sim d_0^2/2$，因而 $d_0\sim\sqrt{2\eta}$，最低阈值能量 $d_0^2/a^2\sim2\eta/a^2=\lambda/a$。若 $n\ge1$ 固定，$(n\pi+d_n)\tan(d_n/2)\sim n\pi d_n/2$，故 $d_n\sim2\eta/(n\pi)$。该带隙的能量宽度为 $(2n\pi d_n+d_n^2)/a^2\sim4\eta/a^2=2\lambda/a$。两种宽度以能量计都是 $\lambda$ 的一阶量，但系数不同。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**18.1** 对 $x\in[j,j+1]$，绝对连续性和 Cauchy–Schwarz 给 $|u(j)|\le |u(x)|+(\int_j^{j+1}|u'|^2)^{1/2}$。平方后使用 $(a+b)^2\le2a^2+2b^2$，在一整个单位区间积分，再对 $j$ 求和，即得到所述界。故 $\mathfrak q(u,u)+\|u\|^2\le(1+2\lambda)\|u\|_{H^1}^2$，而 $\lambda>0$ 又保证左侧至少为 $\|u\|_{H^1}^2$，两个范数等价。$H^1$ 完备，所以型是闭的。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**18.2** 在截断恒为一的 $[-R,R]$ 上，至少包含 $2\lfloor R/a\rfloor$ 个互不重叠的完整单胞。由每胞平方积分相同，

$$
\|u_R\|_2^2\ge2\lfloor R/a\rfloor m_\psi
\ge \frac{m_\psi}{a}R\qquad(R\ge2a).
$$

故可以取 $c=\sqrt{m_\psi/a}$，之后对残差归一化时便有分母按 $\sqrt R$ 增长。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**18.3** 若 Wronskian 为 $W=\psi_1\psi_2'-\psi_1'\psi_2$，跨越格点后两函数连续，导数分别增加 $\lambda\psi_1,\lambda\psi_2$，所以

$$
W^+-W^-=\lambda\psi_1\psi_2-\lambda\psi_1\psi_2=0.
$$

不同 Bloch 乘子对应单胞矩阵不同特征值的两个特征向量，故边界状态向量 $(\psi,\psi')$ 线性无关。二者的行列式就是 Wronskian，因而非零；由跨格点及区间内不变性，它在全线均非零。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**18.4** 所给两解的 Wronskian 为 $W=-2\kappa$，故按定理18.3 的乘积公式，

$$
G_E(x,y)=\frac{e^{-\kappa|x-y|}}{2\kappa}.
$$

在 $x=y$ 左右的一阶导数分别为 $1/2,-1/2$，所以跳跃为 $-1$。由于自由算子为负二阶导数，它在分布中恰给正的单位点质量，这核对了核的前置正号。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**18.5** $|R_E f(x)|\le C(e^{-\kappa|\cdot|}*|f|)(x)$，指数函数的 $L^1$ 范数为 $2/\kappa$。故 $\|R_E f\|_2\le(2C/\kappa)\|f\|_2$，即算子范数不超过 $2C/\kappa$。接近带边时 Bloch 乘子的模可能趋于一，$\kappa=-a^{-1}\log|\rho_+|$ 趋于零，而且核常数也不保证有界，所以这里的估计不提供带边的预解存在性。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**19.1** 此时 $\eta/x=1$，且 $\cos(3\pi/4)=-\sqrt2/2$、$\sin(3\pi/4)=\sqrt2/2$，故 $f_0=0$，能量确处第一带内部。$n=0,a=1$ 给 $\mathcal N(E)=\arccos0/\pi=1/2$。五个单胞的离散相位为 $2\pi j/5$，满足 $\cos\theta_j\ge0$ 的恰是 $j=0,1,4$，故 $\mathcal N_5(E)=3/5$。差值 $1/10$ 不超过通用误差 $2/5$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**19.2** 四个相位为 $0,\pi/2,\pi,3\pi/2$。偶数带满足 $f_n=\cos\theta$，而 $f_n$ 随能量由一降至负一，故最低能量相位零、最高能量相位 $\pi$，两者各是一重；居中半迹零对应 $\pi/2,3\pi/2$，为二重。奇数带满足 $f_n=-\cos\theta$，两个带边相位对换，最低为 $\pi$、最高为零，仍各一重；居中两个相位不变，重数二。每带相加都是四。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**19.3** 开隙内没有新的特征值，之前的 $0,\ldots,n$ 共 $n+1$ 条完整谱带各贡献 $N$ 个态。因此

$$
\mathcal N_N(E)=\frac{(n+1)N}{Na}=\frac{n+1}{a},
\qquad\mathcal N(E)=\frac{n+1}{a}.
$$

有限环只在部分谱带的相位截取上发生整数取整误差，这里全部计完整谱带，故不存在该项误差。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**19.4** 在谱带中 $v=f_n(a\sqrt E-n\pi)$ 严格从一降到负一，且 $|D'(E)|dE=-dv$。故

$$
\int_{L_n}^{U_n} g(E)\,dE
=\frac1{\pi a}\int_{-1}^1\frac{dv}{\sqrt{1-v^2}}
=\frac1a.
$$

最后一积分可取 $v=\cos\theta$ 得 $\pi$。两端的原积分奇性为 $|E-E_*|^{-1/2}$，指数大于 $-1$，故都可积。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**19.5** $\eta=\lambda a/2=1$，$U_0=(\pi/2)^2=\pi^2/4$，能量导数模为 $|D'(U_0)|=\eta/(2U_0)=2/\pi^2$。代入推论19.4，

$$
g(E)\sim\frac1{2\pi}\sqrt{\frac1{\pi^2}}\,(U_0-E)^{-1/2}
=\frac1{2\pi^2}(U_0-E)^{-1/2}.
$$

这里微分量为能量，若直接把波数判别式的导数当成能量导数会给错误的前置常数。

</div>

## 第二十章

[回到本章习题](20_lattice_green_function_and_single_defect_bound_state.md#习题)

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1** $r=-1/2$，平方根 $\sqrt{E^2-4}=3/2$，所以 $g_0=-2/3$、$g_1=1/3$、$g_2=-1/6$。除零点外，$E=r+r^{-1}$ 保证递推；零点有 $Eg_0-g_1-g_{-1}=5/3-2/3=1$，符合单位点源。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2** 格点整体平移是保持 $\ell^2$ 范数的酉算子，并且和自由链 $H_0$ 交换。它把零点缺陷搬到 $m$，所以 $E$ 仍为 $\operatorname{sgn}(v)\sqrt{4J^2+v^2}$，归一化向量改为
$$
u_n=\sqrt{\frac{1-r_*^2}{1+r_*^2}}\,r_*^{|n-m|}.
$$

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3** 写 $p=|r_*|\in(0,1)$。由带外递推和标量缺陷条件，
$$
p+p^{-1}=\frac{|E_*|}{J},\qquad
p^{-1}-p=\frac{|v|}{J}.
$$
因此 $|u_0|^2=(1-p^2)/(1+p^2)=|v|/|E_*|$。小改动时该比例趋零，振型分布在很多格点；强改动时该比例趋一，归一化的平方质量留在缺陷点。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4** $W=W^{-1}$。任意相邻的指数 $n,n+1$ 奇偶相反，所以 $WH_0 W=-H_0$。零点投影与 $W$ 交换，给 $WH_vW=-H_0+v(\delta_0\delta_0^\ast)=-H_{-v}$。本征值随之变号；乘上 $(-1)^n$ 把 $r_*^{|n|}$ 变成 $(-r_*)^{|n|}$，不改振幅的绝对值和范数。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5** 在所有缺陷之外的一段右尾，$E=2J$ 的自由递推重根是 $1$，故 $u_n=a+bn$；$E=-2J$ 时重根为 $-1$，故 $u_n=(-1)^n(a+bn)$。两者只有 $a=b=0$ 才平方可和。任意位置的方程
$$
 J u_{n-1}=(E-v_n)u_n-Ju_{n+1}
$$
允许从两个连续的零点向左推到任何格点，因为始终有 $J>0$。于是整个向量为零；不需对各 $v_n$ 的符号加限制。

</div>

## 第二十一章

[回到本章习题](21_two_lattice_defects_parity_threshold_and_splitting.md#习题)

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1** 方程为 $J(r^{-1}-r)=v(1\pm r)$。在 $0<r<1$，可分别约去 $1+r$ 和 $1-r$，得 $r_+=J/(J+v)$，以及存在时的 $r_-=J/(v-J)$。后者在 $(0,1)$ 当且仅当 $v>2J$。代入给定参数，$r_+=1/4$、$r_-=1/2$，所以 $E_+=17/4$，$E_-=5/2$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2** $J(r^{-1}-r)=v(1-r^2)$。于 $0<r<1$ 约去 $1-r^2$，得到 $r=J/v$，因此反相态需要 $v>J$。在 $v=J$ 恰算到 $r=1$，已经离开约分时允许的区间，也是带边而非带外。即便试在原始递推上找解，带边的自由尾部也不可能非零且平方可和。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3** 在 $\kappa_*$，$vK_+(\kappa_*)=1+e^{-L\kappa_*}>1$，$vK_-(\kappa_*)=1-e^{-L\kappa_*}<1$。由于两通道函数严格递减，回到一的根满足 $\kappa_-<\kappa_*<\kappa_+$。能量 $2J\cosh\kappa$ 在正半轴严格递增，故有结论。点间 Green 响应为正，两处同相时把响应加到本地点源上，反相时则相减，因而两根分处单点根两侧。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4** 对带外 $E$，取第零点和第 $L$ 点方程，得到
$$
 \begin{pmatrix}
 1-v_1g_0&-v_2g_L\\
 -v_1g_L&1-v_2g_0
 \end{pmatrix}
 \binom{u_0}{u_L}=0.
$$
因此行列式 $(1-v_1g_0)(1-v_2g_0)-v_1v_2 g_L^2$ 必为零。反过来非零矩阵解恢复 $u_n=v_1u_0g_n+v_2u_Lg_{n-L}$；该向量在两个缺陷点的取值仍是原来的非零矩阵解，所以也确是非零本征向量。条件是充要的。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5** 单点能量 $E_*=5/2$，衰减因子 $e^{-\kappa_*}=1/2$，于是
$$
 2^L(E_+-E_-)\longrightarrow \frac{2v^2}{E_*}=\frac95.
$$
远距离公式要求两根都已出现；此参数下反相门槛 $3/2>2/L$ 在整数 $L\ge2$ 时成立，但 $L=1$ 时不成立。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1　解。** 因 $\dot u_n=iJ(u_{n+1}+u_{n-1})$，所以
$$
 \partial_t|u_n|^2=2\operatorname{Re}(\bar u_n\dot u_n)
  =-2J\operatorname{Im}(\bar u_n u_{n+1})+2J\operatorname{Im}(\bar u_{n-1}u_n)
  =j_{n-1}-j_n.
$$
对 $u_n=e^{ikn}+r e^{-ikn}$，乘积 $\bar u_nu_{n+1}$ 的两个对角项为 $e^{ik}$ 和 $|r|^2e^{-ik}$，两个交叉项为 $r e^{-ik(2n+1)}$ 和它的共轭，其和实数。故 $j_n=2J\sin k(1-|r|^2)$，没有交叉流量。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2　解。** 在 $E=\varepsilon$，侧支方程变成 $0=\gamma u_0$，故 $u_0=t=1+r=0$，于是 $t=0$、$r=-1$。零点的主链方程给出 $\gamma a=iv r=-iv$，所以 $a=-iv/\gamma$，不必用除以 $E-\varepsilon$ 的消元。左端入射与反射流量分别为 $v$ 与 $-v$，净流量为零，右端透射流量也为零。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3　解。** 由于 $|\varepsilon|>2J$，传播带内 $v>0$ 且 $\Delta\ne0$。在 $T=v^2\Delta^2/(v^2\Delta^2+\gamma^4)$ 中，分子正、分母严格更大，故 $0<T<1$。两边取 $E\to\pm2J$ 的带内极限均有 $v\to0$、$\Delta$ 有界，故 $T\to0$。这是可传播通道趋向零流速的极限；带内没有 $T=0$ 的能量。带内共振零点的入射速度正，不能用同一个理由解释。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4　解。** 在带内，$T=1/2$ 当且仅当 $|E-\varepsilon|v(E)=\gamma^2$。令 $g(E)=(E-\varepsilon)v(E)$，则 $g(\varepsilon)=0$、$g'(\varepsilon)=v_0>0$。因 $v$ 在该内点附近光滑，选一个固定小邻域使 $g'>0$，并让 $\gamma^2$ 足够小到 $\pm\gamma^2$ 都在该邻域的像内。两方程 $g(E)=\pm\gamma^2$ 各有唯一解。局部逆的展开为 $g^{-1}(y)=\varepsilon+y/v_0+O(y^2)$，代入 $y=\pm\gamma^2$ 即得所求。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5　解。** 令 $j_{\rm side}=2\gamma\operatorname{Im}(\bar a u_0)$，取正方向为从主链零格流往旁支。用 $i\dot a=\varepsilon a+\gamma u_0$ 及零格的演化式可得
$$
 \partial_t |a|^2=j_{\rm side},\qquad
 \partial_t|u_0|^2=j_{-1}-j_0-j_{\rm side}.
$$
加和时旁支流量抵消。实能量定态的幅度只乘相位，故 $\partial_t|a|^2=0$，即 $j_{\rm side}=0$。也可直接核对：$E\ne\varepsilon$ 时 $a$ 为 $u_0$ 的实倍数；$E=\varepsilon$ 时 $u_0=0$。没有净流不等于振幅为零。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1　解。** 只有一个可见能量 $\lambda$，其权重是 $\|w\|^2$，所以 $\Sigma(E)=\|w\|^2/(E-\lambda)$，只有 $E=\lambda$ 全反射。暗空间为 $w^\perp$，维数 $m-1$。在 $E\ne\lambda$ 时 $a=w t/(E-\lambda)$ 唯一；在 $E=\lambda$ 时 $t=0$，并且所有散射解的侧支部分为 $a=-iv w/\|w\|^2+d$，其中 $d\in w^\perp$ 任意。增添 $d$ 不改变 $w^*a$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2　解。** 可见权重分别为 $4,1$，所以 $\Sigma(E)=4/(E+1)+1/(E-1)$。令它为零，得 $5E-3=0$，即 $E=3/5$ 在带内。由 (23.3) 有 $t=1$，于是
$$
 a=(EI-A)^{-1}w
   =\begin{pmatrix}2/(8/5)\\1/(-2/5)\end{pmatrix}
   =\begin{pmatrix}5/4\\-5/2\end{pmatrix}.
$$
反馈恰为 $2(5/4)-5/2=0$，但两个旁支振幅都非零。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3　解。** 若半链尾为 $u_n=C e^{ikn}+D e^{-ikn}$，则 $N$ 项模平方的平均为 $|C|^2+|D|^2$ 加上
$$
 2\operatorname{Re}\!\left(C\bar D\frac1N\sum_{n=1}^N e^{2ikn}\right).
$$
因 $0<k<\pi$，几何和有界，交叉项趋零。平方可和要求整个平均为零，故 $C=D=0$。左尾同理。在 $E=\pm2J$，特征方程重根为 $\mp1$，半链尾形为 $(C+Dn)(\mp1)^n$。若 $D\ne0$ 则增长，若 $D=0,C\ne0$ 则模为常数，均不平方可和。故带边也没有带非零主链分量的平方可和本征态；侧支自身仍可有恰在边缘的暗态。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4　解。** 侧支第二个坐标对应 $E=0$，与 $w$ 正交，因此主链为零、侧支 $a=(0,1,0)^\mathsf T$ 是本征态，并张成这一带内暗空间。可见极点为 $-1$ 和 $1$，即两个透射零点。反馈 $\Sigma(E)=1/(E+1)+4/(E-1)$ 的唯一零点是 $E=-3/5$，所以那里完全透射。在 $E=0$，$\Sigma(0)=-3$ 而 $v=2$，故 $T(0)=4/(4+9)=4/13$。暗态的存在并没有迫使透射在该能量处取得极值。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5　解。** 令 $C=v_0/(2\gamma^2)$，代 $x=C\delta^2 y$ 入反馈式，得到
$$
 \frac{\Sigma}{v}
 =-\frac{v_0}{v}\frac{y}{1-C^2\delta^2 y^2}.
$$
在固定的有界 $y$ 区间，$\delta\to0$ 时能量留在带内，$v_0/v$ 一致趋一，另一个分母也一致趋一，因此该比值一致趋于 $-y$，代入 $T=1/[1+(\Sigma/v)^2]$ 即有结论。任意足够小的正 $\delta$ 都有 $T(\varepsilon)=1$；若直接取 $\delta=0$，反馈在 $\varepsilon$ 有一个权重 $2\gamma^2$ 的可见极点，且有一个暗态，此时 $T(\varepsilon)=0$。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 记 $\delta=v-v_0$。在行波基中，导线转移 $T(v_0,E)$ 是对角阵；其余只有左上元增量 $\delta$。把这个增量施加到第一列 $(e^{ik},1)^{\mathsf T}$，再用 $Z_k^{-1}$ 的第二行 $(-1,e^{ik})/(2i\sin k)$，可得 $\beta=-\delta e^{ik}/(2i\sin k)$。因此
$$
                    \mathcal T_1=\frac1{1+\delta^2/(4\sin^2 k)}.
$$
势值不改时 $\delta=0$，没有反射；离近带边时固定势差的反射一般变强。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** 令 $(t,0)^{\mathsf T}=M(1,r)^{\mathsf T}$。第二行给 $r=-\beta/\bar\alpha$；代入第一行并用行列式为一，得 $t=1/\bar\alpha$。因此 $|t|^2=|\alpha|^{-2}$，且 $|r|^2+|t|^2=(|\beta|^2+1)/|\alpha|^2=1$，这两项是同势导线上的流比。Frobenius 范数平方为 $2|\alpha|^2+2|\beta|^2=4|\alpha|^2-2$，所以透射率是 $4/(\|M\|_F^2+2)$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** $T(v_B,E)^{-1}=\begin{pmatrix}0&1\\-1&v_B-E\end{pmatrix}$，乘以 $T(v_A,E)$ 得 $\begin{pmatrix}1&v_A-v_B\\0&1\end{pmatrix}$。对 $y\ne0$，方向比 $x/y$ 在迭代下等差改变，步长非零，故其轨道不可能包含在有限不变集中。剩下的唯一候选 $[1:0]$ 被 $T(v_A,E)$ 送到 $[v_A-E:1]$，不是同一方向。因此不存在非空有限不变集。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** $E-v_0$ 不变，所以导线波数 $k$ 不变；每个格点的 $v_n-E$ 也不变，故转移矩阵和完整乘积不变。由范数极限，Lyapunov 指数在相应平移后的新能量上等于原值。由共轭矩阵公式，有限样本的透射率恰好也不变。这是加同一个势能常数不会改变相对波动的离散版本。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 在 $E=v$，$T(v,v)=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，故两个相邻同势格点的矩阵积为 $-I$。在导线基下仍是 $-I$，没有反向波，透射率为一。单个格点因 $v\ne v_0$ 而有 $\mathcal T_1=[1+(v-v_0)^2/(4\sin^2 k)]^{-1}<1$，两次相乘就小于一。实际并非乘概率，而是先乘带相位的矩阵。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $T(v_A,v_A)=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$，平方后为 $-I$，故与任何 $B$ 单元矩阵对易。完整样本在共振点的乘积为 $(-1)^{m_A}T(v_B,v_A)^{2m_B}$，不依赖排列。若从中间截断，有一张 $T(v_A,v_A)$ 没有与另一张同类矩阵结对；它不是标量矩阵，并且一般会引入反射，因此不能把它算进 $(-1)^{m_A}$ 再随意重排。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** $v_0=1$ 与 $B$ 势匹配，$T_B$ 在导线的行波基中对角，所以 $D_B$ 也对角，$\mathcal T=1$。$v_0=0$ 时导线波数为 $k=\pi/2$，单个 $B$ 格点在导线基中的 $|\beta|=1/2$。又因 $\operatorname{tr}T_B=1$、$\det T_B=1$，有 $T_B^2=T_B-I$，左下元的模仍为 $1/2$。因此 $\mathcal T=1/(1+1/4)=4/5$，说明共振时不匹配的导线仍可有反射。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** $T_B=\begin{pmatrix}2&-1\\1&0\end{pmatrix}=I+K$，$K=\begin{pmatrix}1&-1\\1&-1\end{pmatrix}$、$K^2=0$，故 $T_B^{2m_B}=I+2m_BK$。导线 $k=\pi/2$ 时单个 $B$ 的 $|\beta|=|2-0|/(2\sin(\pi/2))=1$；减去恒等矩阵不改左下元，所以 $\beta$ 在总乘积中的模是 $2m_B$。于是 $\mathcal T_{2N}=1/(1+4m_B^2)$，$N^2\mathcal T_{2N}\to1/(4p_B^2)$。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** $T_B$ 的绝对半迹是 $3/2$，增长每个 $B$ 格点为 $\lambda=\operatorname{arcosh}(3/2)$。长度 $2N$ 中有 $2m_B$ 个这样的格点，所以 $\gamma_{\rm site}=(2/5)\lambda$，且 $\log\mathcal T_{2N}/(2N)\to-(4/5)\lambda$。如果把 $\log\|P_{2N}\|$ 除以 $N$ 而不是 $2N$，所得每单元指数是 $(4/5)\lambda$，恰多一倍；这不是物理衰减变快，只是长度单位不同。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 共振处 $D_A=-I$，在所有基下都是等距矩阵。$T_B$ 的两根为不同的共轭单位模复数；由一个复特征向量的实部和虚部得到固定实基，使 $T_B$ 变成实旋转，于是 $D_B$ 的范数也为一。在同一基下，失谐 $\varepsilon$ 造成的矩阵差范数至多为 $C|\varepsilon|$，故乘积范数至多为 $(1+C|\varepsilon|)^N$，换回物理基只多固定常数。这个证明不比较不同单元的累积相位如何抵消，也没有给出增长下界，只能控制上界，不能决定更精细的首项。

</div>
