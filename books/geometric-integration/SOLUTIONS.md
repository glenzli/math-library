# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 这里 $s=h\omega=1/2$，缩放后 $(x_0,y_0)=(1/5,1/5)$。显式 Euler 给出
$$
(x_1,y_1)=\left(\frac15+\frac12\cdot\frac15,\,
\frac15-\frac12\cdot\frac15\right)=\left(\frac3{10},\frac1{10}\right).
$$
隐式 Euler 的矩阵是 $B_s=(1+s^2)^{-1}F_s$，所以将上面的两个分量都乘以 $4/5$，得到 $(6/25,2/25)$。按（1.2），辛 Euler 先算出 $y_1=1/10$，再算 $x_1=1/5+(1/2)(1/10)=1/4$。由 $q_1=x_1/2$、$p_1=y_1$，三种方法所得 $(q_1,p_1)$ 依次为
$$
\left(\frac3{20},\frac1{10}\right),\qquad
\left(\frac3{25},\frac2{25}\right),\qquad
\left(\frac18,\frac1{10}\right).
$$
由命题 1.2 与命题 1.3，每步的面积倍数分别为 $5/4$、$4/5$、$1$。定义 1.1 后的缩放说明表明，这些倍数在 $(q,p)$ 平面中也相同。因而 $n$ 步后的面积依次为 $A(5/4)^n$、$A(4/5)^n$、$A$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 用（1.3）的记号，先作用 $D_s$，再作用 $V_s$，所以一步矩阵为
$$
T_s=V_sD_s=\begin{pmatrix}1&s\\-s&1-s^2\end{pmatrix}.
$$
两个因子的行列式都为 $1$，故由定义 1.1 的判据，$T_s$ 保有向面积。又因为 $S_s=D_sV_s$，所以 $D_sT_s=S_sD_s$。也就是说，若 $z_{n+1}=T_s z_n$，则 $w_n=D_s z_n$ 满足 $w_{n+1}=S_s w_n$。

由命题 1.4，$\widetilde E_s(w_n)$ 保持不变。将 $w=D_s z=\binom{x+sy}{y}$ 代入，可得新次序所保持的二次式：
$$
\widetilde E_s(D_s z)
=\frac12\bigl((x+sy)^2+y^2-s(x+sy)y\bigr)
=\frac12(x^2+y^2+sxy).
$$
$D_s$ 可逆，且 $z_n$ 与 $w_n$ 的分量互为固定线性组合，所以其中一列状态有界当且仅当另一列有界。又因为 $w_0=D_s z_0$ 遍历整个平面，命题 1.6 给出同样的稳定范围 $0\le s<2$。在 $s=2$ 时，$w_0=\binom{x_0+2y_0}{y_0}$ 的两个分量相等才会有界，故所求初值恰在线 $x_0=-y_0$ 上。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 记 $a=1-s/2>0$、$b=1+s/2$。由命题 1.4，同一个守恒值既满足
$$
aE(z_n)\le \widetilde E_s(z_n)=\widetilde E_s(z_0)\le bE(z_0),
$$
也满足
$$
aE(z_0)\le \widetilde E_s(z_0)=\widetilde E_s(z_n)\le bE(z_n).
$$
由于 $E(z_0)>0$，两式分别给出比值的上界 $b/a$ 和下界 $a/b$。上界比 $1$ 大 $2s/(2-s)$，下界比 $1$ 小 $2s/(2+s)$。因此相对误差至多为 $2s/(2-s)$。使这个上界不超过 $1/20$，等价于 $41s\le2$，所以一个充分条件是 $0\le h\le 2/(41\omega)$。

当 $s=\sqrt2$ 时，取 $z_0=\binom{1}{-1}$。由（1.3），$z_1=\binom{-1-\sqrt2}{-1-\sqrt2}$。初值在线 $x=-y$ 上，故 $\widetilde E_s(z_0)=bE(z_0)$；一步后在线 $x=y$ 上，故 $\widetilde E_s(z_1)=aE(z_1)$。这两个等号可直接由（1.4）验证。再用修正能量守恒，得到 $E(z_1)/E(z_0)=b/a$，正好达到上界。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 由（1.4），修正能量为零等价于 $x^2+y^2-sxy=0$。设
$$
m_\pm=\frac{s\pm\sqrt{s^2-4}}2.
$$
这两个数的和为 $s$，积为 $1$，且 $m_+>1$、$0<m_-<1$。将二次式分解为 $(y-m_+x)(y-m_-x)$，得到两条直线 $y=m_+x$、$y=m_-x$。

对其中一个斜率 $m$，有 $s=m+1/m$。将状态 $\binom{1}{m}$ 代入（1.2），得到
$$
y^+=m-s=-\frac1m,\qquad
x^+=1+s y^+=1-\frac{s}{m}=-\frac1{m^2}.
$$
因此 $S_s\binom{1}{m}=(-1/m^2)\binom{1}{m}$。在线 $y=m_+x$ 上，每步长度乘以 $m_+^{-2}<1$，状态趋于零；在线 $y=m_-x$ 上，每个非零状态的长度每步乘以 $m_-^{-2}>1$。

记 $v_\pm=\binom{1}{m_\pm}$。两向量斜率不同，线性无关，故任一初值唯一写成 $z_0=a v_++b v_-$。若不在 $y=m_+x$ 上，则 $b\ne0$。由逆三角不等式，
$$
\lVert S_s^n z_0\rVert_2
\ge |b|m_-^{-2n}\lVert v_-\rVert_2
  -|a|m_+^{-2n}\lVert v_+\rVert_2.
$$
第一项趋于无穷，第二项趋于零，因此这时轨道无界。收缩直线确实包含了全部有界初值。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 命题 1.3 适用于每个单步，所以无论怎样交替，每一步都保有向面积。$1$ 和 $7/4$ 都小于 $2$，因此由命题 1.6，分别固定使用这两个步长时，迭代都稳定。

先用 $S_1$，再用 $S_{7/4}$。按（1.3）相乘，两步合成矩阵是
$$
P=S_{7/4}S_1
=\begin{pmatrix}-7/4&-5/16\\-1&-3/4\end{pmatrix}.
$$
它的特征多项式是 $\lambda^2+\tfrac52\lambda+1=(\lambda+2)(\lambda+\tfrac12)$。求特征值 $-2$ 对应的向量，方程 $(P+2I)z=0$ 化为 $4x-5y=0$，可取 $z_0=\binom{5}{4}$。每两步重复同一个合成矩阵，因此 $z_{2k}=P^kz_0=(-2)^kz_0$，这列状态无界。

命题 1.6 的条件是反复使用同一个固定步长。命题 1.4 中保持的二次式依赖于 $s$；交替更新时，两个单步分别保持各自的二次式，不能把这两条等式接成同一个守恒等式。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 由第 2.1 节的蛙跳写法，
$$
(q_{n+1}-q_n)-(q_n-q_{n-1})
=s(p_{n+1/2}-p_{n-1/2})=-s^2q_n,\qquad n\ge1.
$$
移项即得所需递推。设 $a_s=1-s^2/2$，由式（2.1）的第一行，$q_1=a_s q_0+s p_0$。

若 $s\ne0$，第一行也说明只能取
$$
p_n=\frac{q_{n+1}-a_s q_n}{s},\qquad n\ge0.
$$
还要验证这个取法满足式（2.1）的第二行。由位置递推，$q_{n+2}=2a_s q_{n+1}-q_n$，所以
$$
p_{n+1}
=\frac{a_s q_{n+1}-q_n}{s}
=a_s p_n+\frac{a_s^2-1}{s}q_n
=a_s p_n-s(1-s^2/4)q_n.
$$
这就是第二行，因而恢复的速度序列存在且唯一。

若 $s=0$，必须取 $q_1=q_0$；递推随后给出所有 $q_n=q_0$。式（2.1）此时为 $V_0=I$，故 $p_n=p_0$。任何实数 $p_0$ 都和这条常值位置序列相容，位置本身不能确定它。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 第 2.1 节的剪切矩阵满足 $K_uK_v=K_{u+v}$，这是把两个矩阵相乘得到的。取 $C_s=K_{-s/2}$。由式（2.1），
$$
C_sV_s C_s^{-1}
=K_{-s/2}K_{s/2}D_sK_{s/2}K_{s/2}
=D_sK_s=E_s.
$$
因此 $\lambda I-E_s=C_s(\lambda I-V_s)C_s^{-1}$，取行列式可知二者的特征多项式相同。

但是，改变步长符号时也改变了坐标变换。由命题 2.3，
$$
E_{-s}=C_{-s}V_s^{-1}C_{-s}^{-1},
\qquad
E_s^{-1}=C_s V_s^{-1}C_s^{-1}.
$$
当 $s\ne0$ 时，$C_{-s}=K_{s/2}$ 不等于 $C_s$，不能把这两个式子当作同一个共轭。实际比较左上角，$E_{-s}$ 的是 $1-s^2$，$E_s^{-1}$ 的是 $1$，所以它们确实不等。

最后，$C_s z_n$ 的第二分量为 $p_n+\frac{s}{2}q_n$。定义 2.1 中，到达第 $n$ 步的末尾半步给出 $p_n=p_{n-1/2}-\frac{s}{2}q_n$，所以该分量正是 $p_{n-1/2}$。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** 在 $|s|<2$ 时，命题 2.5 的证明给出守恒量 $H_s(q,p)=\tfrac12(r_s^2q^2+p^2)$。由于 $0<r_s\le1$，对每个状态 $z$ 都有
$$
r_s^2H(z)\le H_s(z)\le H(z).
$$
于是 $H(z_n)\ge H_s(z_n)=H_s(z_0)\ge r_s^2H(z_0)$，得到下界。另一方面，$r_s^2H(z_n)\le H_s(z_n)=H_s(z_0)\le H(z_0)$，除以 $r_s^2$ 得到上界。

当 $s=\sqrt{2}$ 时，$r_s^2=1/2$，式（2.1）给出
$$
V_s=\begin{pmatrix}0&\sqrt{2}\\-1/\sqrt{2}&0\end{pmatrix}.
$$
取 $z_0=(1,0)^{\mathsf T}$，一步后为 $(0,-1/\sqrt{2})^{\mathsf T}$，所以 $H(z_1)/H(z_0)=1/2$，下界取等。取 $z_0=(0,1)^{\mathsf T}$，一步后为 $(\sqrt{2},0)^{\mathsf T}$，能量比为 $2$，上界取等。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 记 $s=\omega h$、$\beta=n\theta_s$。当 $n$ 足够大时，$s<2$，由命题 2.6 的相位展开，
$$
\beta-\omega T=n(\theta_s-s)=nO(s^3)=O(h^2),
$$
其中 $T$ 和 $\omega$ 固定。由 $1-r_s=(s^2/4)/(1+r_s)$ 及 $r_s\to1$，有 $r_s=1+O(h^2)$ 和 $r_s^{-1}=1+O(h^2)$。把式（2.3）写开，
$$
V_s^n=\begin{pmatrix}
\cos\beta&r_s^{-1}\sin\beta\\
-r_s\sin\beta&\cos\beta
\end{pmatrix}.
$$
正弦和余弦的导数绝对值都不超过 $1$，故在 $\beta$ 和 $\omega T$ 处的函数值之差都是 $O(h^2)$。再结合两个伸缩因子的估计，$V_s^n-R(\omega T)$ 的每个元素都是 $O(h^2)$。乘以固定的 $z_0$ 后，欧氏范数仍是 $O(h^2)$。

由练习 2.2，$E_s^n=K_{-s/2}V_s^n K_{s/2}$。右端最先作用的 $K_{s/2}$ 把 $(1,0)^{\mathsf T}$ 变为 $(1,-s/2)^{\mathsf T}$，最后作用的 $K_{-s/2}$ 不改位置。因此辛 Euler 的位置分量为
$$
\cos\beta-\frac{s}{2r_s}\sin\beta .
$$
在 $T=\pi/(2\omega)$ 时，$\beta=\pi/2+O(h^2)$，所以 $\cos\beta=O(h^2)$、$\sin\beta=1+O(h^2)$。代入 $s=\omega h$ 后，数值位置为 $-\omega h/2+O(h^2)$。真解在该时刻的位置是 $\cos(\pi/2)=0$，这也就是所求误差。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 真解在 $T_m$ 的转角为 $\omega T_m=n_m s_m=2\pi k_m$，所以位置始终等于 $1$。由于 $m\ge4$，有 $0<s_m<2$，可以使用命题 2.6。取整给出
$$
12-s_m^2<k_m s_m^2\le12,
$$
故 $k_m s_m^2\to12$。相位展开给出 $(\theta_{s_m}-s_m)/s_m^3\to1/24$；再用 $m s_m=2\pi$，得到
$$
n_m(\theta_{s_m}-s_m)
=2\pi k_m s_m^2\,\frac{\theta_{s_m}-s_m}{s_m^3}
\longrightarrow \pi.
$$
对给定的初值 $(1,0)^{\mathsf T}$，式（2.3）给出第 $n_m$ 步的位置为 $\cos(n_m\theta_{s_m})$。减去整数圈 $n_m s_m=2\pi k_m$ 不改变余弦，所以数值位置趋于 $\cos\pi=-1$。

最后，对每条步长为 $h_m$ 的轨道，命题 2.5 的证明给出
$$
r_{s_m}\|z_n\|_2\le \|P_{s_m}z_n\|_2
=\|P_{s_m}z_0\|_2=r_{s_m}.
$$
因 $r_{s_m}>0$，可取共同上界 $1$。这些轨道始终有界，却在所选时刻与真解相差近半圈。这不违背练习 2.4 的估计，因为这里的终点时刻 $T_m=2\pi k_m/\omega$ 趋于无穷，并未固定。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解。** 两子流是 $\phi_A^h(x,y)=(x+h,y)$、$\phi_B^h(x,y)=(x,y+hx)$。真系统中 $x(t)=x+t$，积分 $y'(t)=x+t$ 得 $\phi_F^h(x,y)=(x+h,y+hx+h^2/2)$。先 $A$ 后 $B$ 时，竖向增量使用 $x+h$，所以增量为 $hx+h^2$；先 $B$ 后 $A$ 时，竖向增量为 $hx$，两种方法的最终横坐标均为 $x+h$。Strang 步在竖移时用中间的横坐标 $x+h/2$，故恰好是精确坐标。

由于 $DA=0$、$DB\,A=(0,1)$，有 $[A,B]=(0,1)$。两种 Lie–Trotter 的竖向误差依序是 $h^2/2$、$-h^2/2$，正合（3.2）。非零交换子只判定了 Lie–Trotter 的二次误差，并没有要求 Strang 的三次误差也非零。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解。** 两子流分别是 $x\mapsto x+h$、$x\mapsto e^h x$。用积分因子解完整方程 $x'=1+x$，得真流 $e^h x+(e^h-1)$。式（3.1）给出
$$
L_h(x)=e^h x+h e^h,\qquad S_h(x)=e^h x+\tfrac h2(e^h+1).
$$
两种方法每一步的误差都与初值无关，分别为
$$
d_h^{\mathrm L}=h e^h-(e^h-1)=\tfrac12 h^2+O(h^3),\qquad
d_h^{\mathrm S}=\tfrac h2(e^h+1)-(e^h-1)=\tfrac1{12}h^3+O(h^4).
$$
用其中一个数值步重复 $n$ 次，带符号的误差满足 $e_{j+1}=e^h e_j+d_h$、$e_0=0$。因此误差为
$$
e_n=d_h(1+e^h+\cdots+e^{(n-1)h})
=d_h\,\frac{e^T-1}{e^h-1}.
$$
因为 $e^h-1=h+O(h^2)$，两种误差分别是 $(e^T-1)h/2+O(h^2)$、$(e^T-1)h^2/12+O(h^3)$。固定 $T>0$ 时，这两个首项系数都不为零，所以确实分别只到一阶与二阶。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解。** 对固定 $z$ 记 $u(t)=\phi_A^t(z)$、$Y(t)=D\phi_A^t(z)$。变分方程给出 $Y'=DA(u)Y$，故 $Y(t)B(z)$ 满足 $b'=DA(u)b$，且初值为 $B(z)$。另一个候选 $B(u(t))$ 的导数为 $DB(u)A(u)=DA(u)B(u)$，初值相同。所以两个候选相等，所有 $t$ 都适用。

固定 $t$，对 $s\mapsto \phi_A^t(\phi_B^s(z))$ 用链式法则及上面的恒等式，可知它沿 $B$ 流动，且 $s=0$ 时从 $\phi_A^t(z)$ 出发。唯一性给出 $\phi_A^t(\phi_B^s(z))=\phi_B^s(\phi_A^t(z))$。最后对 $w(t)=\phi_A^t(\phi_B^t(z))$ 求导，在外层时间参数上产生 $A(w(t))$，在内层初值上产生 $D\phi_A^t(\phi_B^t(z))B(\phi_B^t(z))=B(w(t))$。这条曲线对所有实数 $t$ 有定义，并从 $z$ 出发解 $\dot w=(A+B)(w)$，所以 $A+B$ 完备，且其流就是该复合。用两个流交换及 $\phi_A^{h/2}\circ\phi_A^{h/2}=\phi_A^h$，可知 $L_h$、$S_h$ 都恰好是真流。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解。** 写 $q\wedge p=q_1p_2-q_2p_1$。由于 $\nabla V(q)=2W'(\|q\|^2)q$，动量子步由 $p$ 减去一个与 $q$ 平行的向量，$q\wedge p$ 的变化为零。位置子步给 $q$ 加上 $(t/m_0)p$，其与 $p$ 的楔积也为零。故每个子步都保持 $\ell$，复合照样保持。

对于所给振子，$p_{1/2}=(-1/2,0)$，$q_1=(1/2,0)$，$p_1=(-3/4,0)$。能量从 $1/2$ 变成 $\tfrac12((1/2)^2+(3/4)^2)=13/32$。保持角动量并不要求保持原能量。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解。** 固定参数的漂移有雅可比
$\left(\begin{smallmatrix}1&t\\0&1\end{smallmatrix}\right)$，行列式为 $1$。二维中对任意矩阵 $D$ 都有 $D^{\mathsf T}JD=(\det D)J$，所以每个这种漂移都是辛映射，有限复合仍然是辛映射。也可直接把事先给定的全部漂移参数相加，得到同一族中的另一个固定参数漂移。

若一步是 $(q,p)\mapsto(q+\tau(q)p,p)$，其导数为
$$
\begin{pmatrix}1+p\tau'(q)&\tau(q)\\0&1\end{pmatrix}.
$$
在 $(1,1/2)$，$\tau'=2$，行列式为 $2$，因而在那里不辛。命题 3.7 的变分方程是对固定流时间求初值导数，这里求导时还会对 $\tau(q)$ 多求一次，附加项正是 $p\tau'(q)$。对每个固定时间的流都有辛性，不能把流时间替换成初值函数而仍援用此结论。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 数值步为
$$
q_1=q+hp-\tfrac12h^2 q^2,\qquad
p_1=p-\tfrac h2(q^2+q_1^2).
$$
展开 $q_1^2=q^2+2hqp+h^2(p^2-q^3)+O(h^3)$ 得
$p_1=p-hq^2-h^2qp+\frac{h^3}{2}(q^3-p^2)+O(h^4)$。真流中，在初值点有 $q''=-q^2$、$q'''=-2qp$，以及 $p''=-2qp$、$p'''=2q^3-2p^2$。于是两个真流分量是
$$
q+hp-\tfrac12h^2q^2-\tfrac13 h^3qp+O(h^4),\qquad
p-hq^2-h^2qp+\tfrac13 h^3(q^3-p^2)+O(h^4).
$$
数值减真解，三阶系数差为 $(qp/3,(q^3-p^2)/6)$。式（4.3）给出 $H_2=qp^2/6-q^4/24$，其 Hamilton 向量场为 $(\partial_p H_2,-\partial_q H_2)=(qp/3,(q^3-p^2)/6)$，符号和大小一致。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 交换 $\mathsf a=\mathcal D_{X_V}$、$\mathsf b=\mathcal D_{X_T}$ 后，（4.5）的差变为
$-\tfrac1{24}[\mathsf b,[\mathsf b,\mathsf a]]+\tfrac1{12}[\mathsf a,[\mathsf a,\mathsf b]]$。用（4.2）和定理 4.2 已算出的两个括号，得到
$$
H_2^{\mathrm{pos}}
=\tfrac1{12}g^{\mathsf T}M^{-1}g-\tfrac1{24}v^{\mathsf T}D^2V\,v.
$$
新步仍为前后同一子流的对称复合，四阶系数同样由三阶系数及 $P_{-h}P_h=I$ 确定，所以确实匹配到四阶。对振子，
$$
H_2^{\mathrm{pos}}=\omega^4q^2/12-\omega^2p^2/24,\qquad
H_2=\omega^2p^2/12-\omega^4q^2/24.
$$
二者之差为 $(\omega^4q^2-\omega^2p^2)/8$，$\omega>0$ 时不是常数。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 这里 $V'(q)=\omega^2\sin q$、$V''(q)=\omega^2\cos q$，所以
$$
H_2(q,p)=\omega^2p^2\cos q/12-\omega^4\sin^2q/24.
$$
$H,H_2$ 对 $q$ 都是 $2\pi$ 周期的。数值步在 $q$ 平移整数倍 $2\pi$ 时只是把输出的 $q$ 同样平移，修正精确流也如此，因为向量场的系数周期。固定一个动量界 $P$，只需把初值平移到 $[0,2\pi]\times[-P,P]$ 应用定理 4.2 与推论 4.4 证明中的单步估计。故对于任意 $q$、$|p|\le P$，修正能量的一步变化都至多为同一个常数乘 $h^5$；$|H_2|$ 在这条无限长的带内也一致有界。

令 $E_0=H(q_0,p_0)$，取 $P=\sqrt{2(E_0+2)}$。若能量不超过 $E_0+1$，由 $V\ge0$ 得 $|p|\le\sqrt{2(E_0+1)}$。从（3.4）知 $|p_1-p|\le h\omega^2$，所以充分小的 $h$ 下从这个较小界出发的一步还满足 $|p_1|\le P$。反设第 $j$ 步首次超过 $E_0+1$，且 $jh\le c h^{-2}$。则到这一步的所有动量都不超过 $P$。逐步相加单步变化并去掉初末端的 $h^2H_2$，得到
$$
H(q_j,p_j)-E_0\le 2h^2\sup_{|p|\le P}|H_2|+C_P jh^5
\le (2\sup_{|p|\le P}|H_2|+cC_P)h^2<1
$$
（充分小的 $h$），矛盾。因此所有动量在所需时间范围内有界，同样的累加估计给出绝对能量误差上界。无需求解提升到实轴后的 $q$ 是否有界。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 对 $K_{a,b}$，正则系统是 $\dot q=ap,\ \dot p=-bq$。设 $\xi=h\sqrt{ab}>0$，矩阵指数在时间 $h$ 给出
$$
\begin{pmatrix}
\cos\xi&\sqrt{a/b}\sin\xi\\
-\sqrt{b/a}\sin\xi&\cos\xi
\end{pmatrix}.
$$
速度 Verlet 的矩阵在坐标 $(q,p)$ 下是
$\left(\begin{smallmatrix}1-s^2/2 & h\\-h\omega^2 r_h^2&1-s^2/2\end{smallmatrix}\right)$，其中 $s=\omega h$、$r_h$ 如第 4.4 节。上侧非对角元为正，故 $\sin\xi>0$；取两侧非对角元的绝对值之比，得 $b/a=\omega^2 r_h^2$。再比较两个对角元，$\cos\xi=1-s^2/2=\cos\theta_h$，且 $0<\theta_h<\pi$。结合正弦的正号和 $\xi>0$，只有 $\xi=\theta_h+2\pi k$，其中 $k$ 为任意非负整数。这些角的正弦为 $\sin\theta_h=s r_h$，所以两非对角元也确实匹配。

写 $\gamma=\omega r_h>0$，全部解为
$$
a=\frac{\theta_h+2\pi k}{h\gamma},\qquad
b=a\gamma^2,\qquad k=0,1,2,\ldots .
$$
要求转角在 $(0,\pi)$ 时只有 $k=0$，就是式（4.7）。同一张一步映射只能识别转过的余角，不能看出是否多走了整圈。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 由（3.2）与（4.2），辛 Euler 相对真流的二阶差是 $\frac12[X_V,X_T]=\frac12 X_{\{T,V\}}$。另一方面，在 $H+hH_1$ 的时间 $h$ 流里，改动的向量场贡献 $h^2X_{H_1}$ 到二阶项；二次时间项里再使用这个改动，只可能影响三阶及更高。匹配二阶便要求
$$
X_{H_1}=\tfrac12 X_{\{T,V\}},\qquad
H_1=\tfrac12\{T,V\}=-\tfrac12v^{\mathsf T}g.
$$
若另有修正函数在每个紧集上也匹配二阶，它的 Hamilton 向量场须与上式相同。因 $J$ 可逆，差的梯度为零；相空间 $\mathbb R^{2m}$ 连通，故只差常数。

固定 $h$ 后，$H+h H_1$ 沿自己的流守恒；与 $L_h$ 的一步点差为 $O(h^3)$。和推论 4.4 一样，在数值点所在紧集的稍大紧邻域用中值估计，得到每一步的修正能量变化至多为 $C_K h^3$。逐步相加，并减去初末端的 $hH_1$，得到
$$
|H(z_n)-H(z_0)|\le 2h\sup_K|H_1|+C_K n h^3.
$$
若 $nh\le c h^{-1}$，第二项至多为 $c C_K h$，这就得到结论。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 两步必须满足 $a+b=1$ 才有正确总时间，又须 $a^3+b^3=0$ 才消掉非零的三次缺陷。但
$$
a^3+b^3=(a+b)(a^2-ab+b^2)=a^2-ab+b^2>0,
$$
因为后者为 $\bigl((a-b)^2+a^2+b^2\bigr)/2$，且 $a,b$ 不同时为零。故两个实系数办不到。对回文三步，条件成为 $2a+b=1$ 和 $2a^3+b^3=0$。实数立方根唯一，第二式强制 $b=-2^{1/3}a$，随后第一式确定 $a=1/(2-2^{1/3})$，所以系数唯一。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 每段漂移保持 $p=1$，每次把子步时间加到 $q$ 上。三个位置为
$$
q_1=\gamma h,\qquad q_2=(\gamma+\beta)h=(1-\gamma)h,\qquad q_3=h .
$$
由于 $1<2^{1/3}<2$，$\gamma>1$，所以 $q_1>h$ 而 $q_2<0$。即使终点正好是一步真漂移的终点，这种分段计算也不在受限区间内进行。如果模型只在区间内有定义，不可用最终时间的正确性替代对子步定义域的核对。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 先作一次往前、再往回，得到 $S_{-h}(S_h(x))=x+h^3(e^{-h}-1)$，所以基步不对称。逐段代入可得组合为
$$
e^h x+h^3\left[\gamma^3\bigl(e^{(\beta+\gamma)h}+1\bigr)+\beta^3e^{\gamma h}\right] .
$$
括号常数项 $2\gamma^3+\beta^3=0$。一次项系数为 $\gamma^3(\beta+\gamma)+\gamma\beta^3=\gamma^3(\beta-\gamma)\ne0$。故首个局部误差是 $\gamma^3(\beta-\gamma)h^4$，不是 $O(h^5)$。这个反例也表明，三个时间系数的排列像一个回文，并不能代替基步自身的时间反演关系。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 定义 $A=\kappa+1/720>0$。一小步的相位差为 $-Ah^5+O(h^7)$。固定步长下同一个线性矩阵迭代，谱相位以 $\theta_h$ 每步相加；真流每步转过 $h$。故未取模的相位差满足
$$
N(h)(\theta_h-h)=-A N(h)h^5+O(N(h)h^7)\longrightarrow -\tau A ,
$$
因为 $N(h)h^5\to\tau$、$N(h)h^7\to0$。对应物理时间 $N(h)h\sim\tau h^{-4}$，无界增长，超出了推论 5.3 的固定时间假设。该算例的相位累积不是那个定理的反例。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 在真轨道邻域内，计算步与真流的一步差至多 $C h^5+\eta(h)$。令 $e_n$ 为计算点与真点的距离，用真流的 Lipschitz 界，
$$
e_{n+1}\le e^{Lh} e_n+C h^5+\eta(h).
$$
若 $nh\le T$，迭代得 $e_n\le T e^{LT}(C h^4+\eta(h)/h)$。右端趋零，故对足够小的 $h$ 可用与推论 5.3 相同的首次离开论证，保证计算点都还在假设的邻域。$\eta(h)=O(h^5)$ 是保持四阶的充分条件。对零向量场，真流和精确的 $M_h$ 都是恒等映射。若实际计算每步在直线上加上同一个正误差 $\eta(h)$，则 $n$ 步后恰相差 $n\eta(h)$，可达 $T\eta(h)/h$ 量级。没有额外的消差条件，不能把累计误差当成一次误差。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 在 $(\omega q,p)$ 中，真系统的矩阵是 $\omega J$，取 $s=\omega h/2$。由命题 6.2，中点步为 $(\operatorname{Id}-sJ)^{-1}(\operatorname{Id}+sJ)$，利用 $J^2=-\operatorname{Id}$ 得矩阵
$$
\frac1{1+s^2}\begin{pmatrix}1-s^2&2s\\-2s&1-s^2\end{pmatrix}.
$$
它是顺时针旋转，角度 $\theta_h=2\arctan(s)$，在 $h\downarrow0$ 时
$$
\theta_h=\omega h-\frac{\omega^3h^3}{12}+O(h^5).
$$
故数值角速度 $\theta_h/h$ 小于 $\omega$（$s>0$ 时 $\arctan s<s$），数值周期 $2\pi h/\theta_h$ 大于真周期 $2\pi/\omega$。圆的半径没有变，所以能量不变；在圆上每步走过多大的角，却是独立的误差。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 由更新式，
$$
\ell^{\mathsf T}(y-x)
=h\int_0^1 \ell^{\mathsf T}J\nabla H((1-s)x+sy)\,ds=0.
$$
线段须留在定义域内，这样前提在每个积分点成立。对两粒子，正则变量取 $(q_1,q_2,p_1,p_2)$，选 $\ell=(0,0,1,1)^{\mathsf T}$。于是 $\ell^{\mathsf T}J\nabla H=-(\partial_{q_1}H+\partial_{q_2}H)=0$：两项分别是 $V'(q_1-q_2)$ 与其相反数。故 $p_1+p_2$ 在每个平均向量场步中精确守恒。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** 写 $A(q,Q)=\int_0^1 V'(q+s(Q-q))\,ds$。有 $Q-q=h(p+P)/2$、$P-p=-hA(q,Q)$，微分后与例题 6.3 的矩阵关系相同，因此
$$
\det D(Q,P)=\frac{1+(h^2/2)A_q}{1+(h^2/2)A_Q}.
$$
只要 $h$ 小，分母非零。若该点的步是辛的，在二维行列式必为 $1$，故 $A_Q=A_q$。令 $\Delta=Q-q$，则
$$
A_Q-A_q=\int_0^1(2s-1)V''(q+s\Delta)\,ds
=\frac{\Delta}{6}V'''(q)+o(|\Delta|),
$$
其中常数项积分为零，$\int_0^1(2s-1)s\,ds=1/6$。任取 $q$，令初始 $p=1$，则由定理 6.1 的展开，$\Delta=h+O(h^2)$。若对所有小的正 $h$ 辛，就有 $A_Q-A_q=0$，除以非零的 $\Delta$ 再取极限得 $V'''(q)=0$。任意 $q$ 都成立，故 $V$ 至多二次。反过来，至多二次的势能对应二次或仿射 Hamilton 量，命题 6.2 已给出小步辛性。一个特定状态的行列式偶然为一，并不能推出在整个相平面上辛。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 从 $P=p-hA(q,Q)$ 消去 $P$，只需解
$$
B(Q)=Q-q-hp+\frac{h^2}{2}A(q,Q)=0 .
$$
若 $V$ 凸，$A_Q=\int_0^1 s V''(q+s(Q-q))\,ds\ge0$，所以 $B'(Q)\ge1$。$B$ 严格递增，向两端无界且符号相反，故有唯一零点；代回给出唯一 $P$。

对 $V(q)=-q^4/4$、$q=p=0$，有 $A(0,Q)=-Q^3/4$，因而 $Q-h^2Q^3/8=0$。三个解为
$$
(Q,P)=(0,0),\qquad
(Q,P)=\left(\frac{\sqrt8}{h},\frac{2\sqrt8}{h^2}\right),\qquad
(Q,P)=\left(-\frac{\sqrt8}{h},-\frac{2\sqrt8}{h^2}\right).
$$
后一坐标用 $P=2Q/h$ 得到。三者都满足更新式并保持初始零能量，但只有原点解在 $h\downarrow0$ 时仍靠近初值。沿定理 6.1 定义的小步分支应取原点，而不是随意挑另一个也保能量的代数根。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 写 $\overline G=\overline\nabla H(x,y)$，由沿线段的链式法则有
$$
H(y)-H(x)=\overline G\cdot(y-x)
=h\overline G^{\mathsf T}J(G_{\rm num}-\overline G)+\overline G\cdot r,
$$
其中 $\overline G^{\mathsf T}J\overline G=0$ 被精确消去。$\|\overline G\|\le G$，由 Cauchy–Schwarz 得题中的界。若所有实际步长均为 $h>0$、各段的梯度统一由 $G$ 有界、残差均满足 $\|r\|\le r_*$ 且积分误差均不超过 $\varepsilon$，则对 $nh\le T$，
$$
|H(z_n)-H(z_0)|\le nG(r_*+h\|J\|\varepsilon)
\le TG\bigl(r_*/h+\|J\|\varepsilon\bigr).
$$
若积分精确而近似迭代没有解出隐式方程，$r$ 仍可能非零，此时实际能量差就是 $\overline G\cdot r$。除非残差为零或与 $\overline G$ 恰好正交，不能仅凭精确积分宣布精确保能量。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 由自由粒子的离散端点导数，
$$
p=P=M(Q-q)/h.
$$
因此相邻位置的增量不变。给定 $q_0,q_1$，位置序列为 $q_j=q_0+j(q_1-q_0)$，每步动量为 $M(q_1-q_0)/h$。加入端点项后，新读数是 $\bar p=p+df_q$、$\bar P=P+df_Q$。给定 $(q,\bar p)$，应先取 $p=\bar p-df_q$，再令 $Q=q+hM^{-1}p$，最后取 $\bar P=p+df_Q$。若记 $S_f(q,p)=(q,p+df_q)$，则新映射为 $\bar F_h=S_f\circ F_h\circ S_f^{-1}$。因此在输入动量按此对应时位置更新相同；若两种方法硬用同一份数字动量，未必得到同一位置序列。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** $q\times Q=(Jq)\cdot Q$，且 $J^{\mathsf T}=-J$，所以其对两端的梯度分别为 $-JQ$、$Jq$。因此
$$
p=(Q-q)/h+\gamma JQ,\qquad P=(Q-q)/h+\gamma Jq.
$$
第一式化为 $(I+h\gamma J)Q=q+hp$。因为 $\det(I+h\gamma J)=1+h^2\gamma^2>0$，所以任意初态给出唯一 $Q$。同时转动两端保持两点间距离和平面有向积，故离散作用量旋转不变。生成方向是 $Jq$，离散 Noether 动量就是 $p\cdot Jq=q\times p$，故它等于 $Q\times P$。

直接算也得到
$$
q\times p=(q\times Q)/h+\gamma q\cdot Q,\qquad
Q\times P=(q\times Q)/h+\gamma Q\cdot q .
$$
两式相等，且这个核对没有把加上的交叉项当作一个独立势能子流。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 对第一种，相邻两项对内部 $q_j$ 的导数为 $-q_j$、$q_j$，总和为零；固定端点时任意内部位置都驻定，也可直接从总和的望远镜消去看出。端点关系是 $p=-q,\ P=-Q$，故 $p\ne-q$ 时不存在一步，$p=-q$ 时任意 $Q$ 都满足第一式，不唯一。

对第二种，两项各给 $q_j$，故所有内部位置须为 $0$。端点关系变成 $p=-q,\ P=Q$；作为单步，从输入判断仍是 $p\ne-q$ 时无解，$p=-q$ 时任意 $Q$。区别在于，要把这个输出再接上一个同类步，新的输入还须满足 $P=-Q$，于是与 $P=Q$ 一起迫使 $Q=0$。这正是内部驻定条件。两种离散作用量的混合导数均为零，所以都不满足定义可逆辛步的正则性前提。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 写 $w=(q+Q)/2$。对两个构形求微分，得到
$$
p=\frac{M(Q-q)}h+\frac h2\nabla V(w),\qquad
P=\frac{M(Q-q)}h-\frac h2\nabla V(w).
$$
相加与相减给出 $(Q-q)/h=M^{-1}(p+P)/2$、$(P-p)/h=-\nabla V(w)$，恰是隐式中点方程。题给点对中 $w=1/2$，$V'(w)=1/8$，两个关系分别给出 $Q-q=1$ 和 $P-p=-1/8$，确实满足这一步。此处混合导数 $-1-\tfrac14V''(1/2)=-19/16$ 非零，因此也属局部正则支。

初始能量为 $289/512$，终点能量为 $225/512+1/4=353/512$，真能量增加 $1/8$。平均向量场步在这条位置割线上应使用 $\int_0^1 V'(s)\,ds=1/4$，而非 $V'(1/2)=1/8$；故这对点不是第六章的平均向量场步，也不与第六章的精确保能量结论冲突。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 记 $c=\cos(\omega h)$、$s=\sin(\omega h)$。解为
$$
\gamma(t)=q\cos(\omega t)+\frac{Q-qc}{s}\sin(\omega t),
$$
它满足两端且在 $s\ne0$ 时唯一。沿此解，$\frac{d}{dt}(\gamma\dot\gamma)=\dot\gamma^2-\omega^2\gamma^2$，所以作用量是端点差 $m[Q\dot\gamma(h)-q\dot\gamma(0)]/2$。代入
$$
\dot\gamma(0)=\omega(Q-qc)/s,\qquad
\dot\gamma(h)=\omega(Qc-q)/s
$$
得
$$
L_h^{\mathrm{ex}}(q,Q)=\frac{m\omega}{2s}\bigl(c(q^2+Q^2)-2qQ\bigr).
$$
直接求导得到 $-D_1 L_h^{\mathrm{ex}}=m\omega(Q-qc)/s$、$D_2L_h^{\mathrm{ex}}=m\omega(Qc-q)/s$，正是两端的真实动量。$s=0$ 时，所有从 $q$ 出发的轨迹都在时间 $h$ 到达 $cq$，不依赖初速度。若指定 $Q\ne cq$，就没有这样的轨迹；若 $Q=cq$，任意初速度均符合位置端点，因而仍不唯一。这不是给定位置和初始动量的连续流有歧义，而是只给两端位置时会丢失信息。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 此时 $G=A$、$W=AM^{-1}A^{\mathsf T}$ 为常矩阵。由 $Aq=b$、$AM^{-1}p=0$，位置约束是 $AM^{-1}p_{1/2}=0$，代入（8.4）得
$$
\lambda=-\tfrac h2 W^{-1}AM^{-1}\nabla V(q),\qquad
p_{1/2}=p-\tfrac h2\Pi^*\nabla V(q).
$$
所以 $Q=q+hM^{-1}p_{1/2}$ 沿仿射平面漂移。中点动量已满足 $AM^{-1}p_{1/2}=0$，代入（8.5）得到
$$
\mu=-\tfrac h2 W^{-1}AM^{-1}\nabla V(Q),\qquad
P=p_{1/2}-\tfrac h2\Pi^*\nabla V(Q).
$$
这就是先半步投影力、再整步切向漂移、再半步投影力的速度 Verlet。若用平面中的线性坐标，两个投影梯度正是受限势能的余切梯度的环境代表；质量矩阵沿该平面的限制给出同一速度读数。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 取 $g(q)=(|q|^2-1)/2$，故 $G=q^{\mathsf T}$。有
$$
W=q^{\mathsf T}M^{-1}q=\frac{9}{50}+\frac{16}{75}=\frac{59}{150},\qquad
q^{\mathsf T}M^{-1}u=\frac75 .
$$
所以质量加权投影为
$$
\Pi_q^*u=u-q\frac{210}{59}
       =(-8/59,\,9/59).
$$
欧氏正交投影是 $u-q(q\cdot u)=u-q(18/5)=(-4/25,\,3/25)$。两者都只从 $u$ 中减去了 $q$ 的倍数，故对任意切向量 $v$（$q\cdot v=0$）读数相同。但是
$$
q^{\mathsf T}M^{-1}\Pi_q^*u=0,\qquad
q^{\mathsf T}M^{-1}(-4/25,\,3/25)^{\mathsf T}=-2/125\ne0 .
$$
因此只有第一个代表换成速度后仍切于圆周。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 令逆向的第一乘子为 $\bar\lambda=-\mu$。由（8.5），逆向中间动量是
$$
P+\tfrac h2\nabla V(Q)-G(Q)^{\mathsf T}\bar\lambda
=P+\tfrac h2\nabla V(Q)+G(Q)^{\mathsf T}\mu=p_{1/2}.
$$
逆漂移 $Q-hM^{-1}p_{1/2}$ 正是 $q$，满足位置约束。令逆向末乘子 $\bar\mu=-\lambda$，则从中间动量再加 $\tfrac h2\nabla V(q)+G(q)^{\mathsf T}\lambda$ 正好还原 $p$，它满足原点的动量约束。

还需确认首个逆向乘子取的是局部小步支。原正则支满足 $Q-q=O(h)$、$\widetilde P-p=O(h)$，而 $G(q)M^{-1}p=0$，故 $G(Q)M^{-1}\widetilde P=O(h)$，由 $W(Q)$ 在附近的可逆性知 $\mu=O(h)$。因此逆向缩放乘子 $\bar\lambda/(-h)=\mu/h$ 有界。由于逆向状态 $(Q,P)$ 趋于 $(q,p)$，原来构造的每个逆向候选都满足定理 8.2 的光滑除幂方程。任取 $h\to0$ 的序列，其缩放乘子的任意聚点必须解 $h=0$ 的方程（8.6），而该方程只有一个解，故候选趋向这个解并最终落在隐函数定理的唯一邻域内。于是逆向真的取该正则支，$F_{-h}=F_h^{-1}$ 在相应局部区域成立。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 在 $g(q)=0$ 的点，乘积求导给出 $\bar G(q)=C(q)G(q)$，所以 $\bar W(q)=C(q)W(q)C(q)^{\mathsf T}$。代入（8.2），
$$
\bar G(q)^{\mathsf T}\bar W(q)^{-1}\bar G(q)
=G(q)^{\mathsf T}W(q)^{-1}G(q),
$$
故投影相同。令
$$
\bar\lambda=C(q)^{-\mathsf T}\lambda,\qquad
\bar\mu=C(Q)^{-\mathsf T}\mu .
$$
此时两次环境动量修正相同，得到同一 $Q,P$，且 $\bar g(Q)=0$ 等价于 $g(Q)=0$，新动量约束也与旧的等价。为确认选支，对切速度 $v$ 有 $g(q)=0,G(q)v=0$，故 $D^2\bar g(q)[v,v]=C(q)D^2g(q)[v,v]$；所有来自 $DC,D^2C$ 的项都消失。于是（8.6）中新的 $\bar\alpha_0$ 正是 $C(q)^{-\mathsf T}\alpha_0$，而上述乘子的缩放趋于它。因此变换后的候选就在新的唯一正则支内，证明一步映射不变。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 设初始速度为 $v=M^{-1}p$。对位置约束求两次时间导数，在初始点得到
$$
G(q)\ddot q+D^2g(q)[v,v]=0.
$$
代入连续方程，得
$$
W(q)\eta=D^2g(q)[v,v]-G(q)M^{-1}\nabla V(q).
$$
由于 $W(q)$ 可逆，这确定了初始反力乘子，并与（8.6）比较得 $\alpha_0=\eta/2$。正则分支有 $\lambda=h(\alpha_0+O(h))$，代入（8.4）便得
$$
Q=q+hv-\frac{h^2}{2}M^{-1}\bigl(\nabla V(q)+G(q)^{\mathsf T}\eta\bigr)+O(h^3).
$$
圆括号内的量乘 $-M^{-1}$ 正是初始加速度，所以它与连续构形 $q(h)=q+hv+\tfrac12h^2\ddot q(0)+O(h^3)$ 有相同的二阶 Taylor 多项式。这里未比较最终动量 $P$ 的同阶展开，也未用稳定性估计将一步误差逐步累加。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 解答。** 阶段方程 $Y=y+\tfrac h2 f(Y)$ 先给 $Y-y=O(h)$，再给 $Y=y+\tfrac h2 f(y)+O(h^2)$。所以
$$
y_+=y+h f(Y)=y+h f(y)+\tfrac{h^2}{2}Df(y)f(y)+O(h^3),
$$
与精确解的二阶 Taylor 展开相同。由 $Y=(y+y_+)/2$ 可见，从 $y_+$ 出发用 $-h$，同一 $Y$ 满足 $Y=y_+-\tfrac h2 f(Y)$，输出是 $y_+-h f(Y)=y$。充分小的步长和局部分支唯一性保证选到的正是这处中点。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 解答。** 显式 Euler 的 $a_{11}=0,b_1=1$，所以 $m_{11}=-1$，$C=I$。连续方程在任一点有 $y^{\mathsf T}f(y)=qp-pq=0$；式 (9.2) 只剩
$$
I(y_+)-I(y)=\frac{h^2}{2}(p^2+q^2)=h^2 I(y).
$$
直接展开也有 $(q+hp)^2+(p-hq)^2=(1+h^2)(q^2+p^2)$。非零状态在每个非零步都增能，说明这不是由真实振子引出的增长。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 解答。** 若 $f(y)=By$，梯形与中点都给 $(I-hB/2)y_+=(I+hB/2)y$。但是一般的 $f((y+y_+)/2)$ 与 $(f(y)+f(y_+))/2$ 不同。对梯形法沿 $y$ 微分，
$$
D\Phi_h(y)=(I-\tfrac h2 Df(y_+))^{-1}(I+\tfrac h2 Df(y)).
$$
今 $f(q,p)=(q^2,-2qp)$，其导数是下三角阵，对角为 $2q,-2q$，故 $\det D\Phi_h=(1-h^2q^2)/(1-h^2q_+^2)$。因为 $q_+-q=\tfrac h2(q^2+q_+^2)>0$ 且 $q>0$，充分小的正 $h$ 下分母正且严格小于分子，行列式大于 $1$。在一个正则自由度中，辛性要求保二维有向面积，这个梯形步一般不辛。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 解答。** 中点的斜率为 $(a^2,-2ab)$，故端点是 $(a\pm h a^2/2,b\mp h ab)$，正号对应终点。设 $r=ha/2$，两端 Hamilton 量分别为
$$
a^2b(1\pm r)^2(1\mp2r)=a^2b(1-3r^2\mp2r^3).
$$
终点减起点为 $-4a^2b r^3=-h^3 a^5b/2$；例如 $a=b=1,h\ne0$ 时不为零。辛性保存的是切向量的配对，不要求任意 Hamilton 函数的值逐步相等。二次量守恒定理也没有承诺保这个三次函数。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 解答。** 由 $q'=p,\ p'=-2W'(|q|^2)q$ 可得
$$
\frac{d}{dt}(q_1p_2-q_2p_1)
=p_1p_2-p_2p_1-2W'(|q|^2)(q_1q_2-q_2q_1)=0 .
$$
$L(q,p)=q_1p_2-q_2p_1$ 虽然不是轴对齐的平方和，仍是四个坐标的二次函数：把每个乘积各放入对称矩阵对应的两处即可。因此可对 $I=L$ 直接用定理 9.1，不用等 $H$ 成为二次函数。定理 9.1 保的是方程的二次不变量，而不单是二次能量。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** $\ell_1(\tau)=(c_2-\tau)/(2d)$，$\ell_2(\tau)=(\tau-c_1)/(2d)$，积分分别为 $(c_2\tau-\tau^2/2)/(2d)$ 和 $(\tau^2/2-c_1\tau)/(2d)$。代入上限 $1$ 时得 $b_1=b_2=1/2$；代入 $c_1,c_2$ 时，用 $c_1c_2=1/6$、$c_i^2=c_i-1/6$，两行依次为 $(1/4,1/4-d)$、$(1/4+d,1/4)$。对角上的 $2(1/2)(1/4)=1/4=b_i^2$；非对角上两项和是 $\tfrac12(1/4-d+1/4+d)=1/4=b_1b_2$。因此全部系数配对满足条件。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 时间阶段恰在 $T_i=h c_i$，因为时间斜率恒为 $1$。于是一步输出为 $h^{m+1}\sum_i b_i c_i^m$。当 $m=0,1,2,3$，相应结果是 $h,h^2/2,h^3/3,h^4/4$，都与精确积分相同。由 $c_i^2=c_i-1/6$ 得 $c_i^4=2c_i/3-5/36$，加权平均为 $7/36$。当 $m=4$，数值结果 $7h^5/36$ 减精确值 $h^5/5$ 得 $-h^5/180$，是一个非零的五次误差项，故一般不能把方法的精度阶数再提高一阶。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 对 $I-zA$ 而言，迹项给 $-z/2$，二次项系数为 $1/16-(1/4-d)(1/4+d)=d^2=1/12$。其伴随矩阵的行和分别是 $1-zd,1+zd$，左乘 $b^{\mathsf T}$ 得 $1$。因此
$$
1+z b^{\mathsf T}(I-zA)^{-1}\mathbf1
=1+\frac{z}{1-z/2+z^2/12}
=\frac{1+z/2+z^2/12}{1-z/2+z^2/12}.
$$
用 $-z$ 会交换分子分母，所以当 $z$ 及 $-z$ 都不是分母的根时乘积为 $1$；在 $z=\pm(3+i\sqrt3),\pm(3-i\sqrt3)$ 时不能把一个零和一个极点直接相乘。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 写 $s=\omega h$。中点法对纯虚参数的乘子为 $(1+is/2)/(1-is/2)$，转角按第二章的约定是 $2\arctan(s/2)=s-s^3/12+O(s^5)$。两阶段 Gauss 的转角是 $s-s^5/720+O(s^7)$。乘以 $N=T/h$，再减 $T\omega$，就有
$$
\begin{aligned}
\text{中点：}&\quad-\frac{T\omega^3h^2}{12}+O(h^4),\\
\text{两阶段 Gauss：}&\quad-\frac{T\omega^5h^4}{720}+O(h^6).
\end{aligned}
$$
两种乘子的模都为 $1$；在归一化的二维振子坐标里，这样的矩阵都是旋转。它们可以在同一个圆周上走，只是每步走的角度相对真解有不同的偏差。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** $z=-10$ 时，式 (10.4) 给 $(1-5+100/12)/(1+5+100/12)=13/43$，中点给 $(1-5)/(1+5)=-2/3$，精确乘子是 $e^{-10}$。前两个乘子的模都小于 $1$，说明它们没有放大这支衰减模；但两者留的振幅都远大于真解，中点还翻了符号。$A$ 稳定保证的是在规定半平面不放大，而不是每一步能准确再现任意快的衰减。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 固定 $h$ 时映射是 $(q+hp,p)$。两个固定时长复合给 $(q+(5/2)p,p)$，Jacobian 行列式为一。挑 $\tau=1+q$ 则给 $(q+p(1+q),p)$，行列式 $1+p$；对应有向面积倍率是 $1+p$（无向面积用其绝对值）。在 $p=1$ 两者的倍率分别为一和二。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 令 $G(u)=u+\kappa u^2/2$，取 $K=G(H)$。有 $X_K=(1+\kappa H)(p,-q)$，半径及 $H$ 沿这条流恒定，所以单位计算时间沿圆周转过的角度大小是 $1+\kappa H$，依半径而变。整个映射是同一个 Hamilton 量 $K$ 的时间一流，因而保持辛形式。用 (11.1) 也可看到 $d\tau\wedge dH=\kappa dH\wedge dH=0$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** $dH=p\,dp$、$d\tau=(1-\tanh^2 p)\,dp$ 都平行于 $dp$，因此楔积为零，映射辛。取 $p=1$ 与 $p=-1$，能量同为 $1/2$，但步长分别为 $2+\tanh1$ 和 $2-\tanh1$。在 $p>0$ 及 $p<0$ 的每一支上均可各自把 $p$ 写成能量的函数，两支的结果无需相同。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** $dH=p_1dp_1+p_2dp_2$、$d\tau=\alpha dq_1$，所以新增项是 $\alpha p_1dq_1\wedge dp_1+\alpha p_2dq_1\wedge dp_2$。给 $p_1=0,p_2=1$，偏差只剩混合项，在第一个坐标平面的两个切向上取值为零，却在 $\partial_{q_1},\partial_{p_2}$ 上取值 $\alpha$。是否辛要比较全部方向的配对，不光各个坐标平面的面积。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 该 Hamilton 流以速度一平移 $q$，不变 $p$。选步后 $Q=q+(1+q)=2q+1$、$P=p$，仍在 $Q>-1$；真逆为 $q=(Q-1)/2,p=P$。若在末点用新步长 $1+Q$ 退回，则得到 $Q-(1+Q)=-1$，不但通常不是原点，而且到达域边界。要撤回的是原来选出的时长，不能假定末点会重新选中它。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** $dt/ds=a$、故 $\tau_s=as$，和初值 $z$ 无关。物理投影是固定时长的 $\varphi_{as}$，所以辛；等价地，(12.3) 中 $d\tau_s=0$，钟的回拉项消失。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 将 (12.2) 除以 $g$ 得 $dq/dt=p,\ dp/dt=-t,\ dp_t/dt=-q$。积分得 $p(t)=p_0-t^2/2$、$q(t)=q_0+p_0t-t^3/6$；并有 $p_t(t)=-p(t)^2/2-tq(t)$。监控函数改变的是 $dt/ds=1+q(t)^2$，即计算时标碰到这些物理时刻的密度，不改变以 $t$ 表示的解。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** $(e^{p_0s}-1)/p_0\to s$，所以时长公式连续。已知 $dH=p_0dp_0$，算楔积时 $d\tau_s$ 的 $dp_0$ 项会消失，只须取其 $dq_0$ 系数 $(e^{p_0s}-1)/p_0$，故
$$
d\tau_s\wedge dH=(e^{p_0s}-1)\,dq_0\wedge dp_0.
$$
在零速时右边为零，也可直接从 $dH=0$ 看出。另一方面 $F_s^*\omega=e^{p_0s}\,dq_0\wedge dp_0$，两式相减恰为原辛形式。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 初值为 $t=0,p_t=-1/2$，故 $K=0$。辛 Euler 给 $P=p-hq=-1/2$、$Q=q+hP=3/4$，另有新钟 $t+h=1/2$、$p_t$ 不变。新 $K$ 是 $(9/16+1/4)/2-1/2=-3/32$。此法对扩展辛形式确实辛，但能量面已偏离；证书不能把「一步辛」当成「一步保 $K$」。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 原 $H$ 在物理轨道上不变，故 $g=f(H)$ 也是常数，$\tau_s=sf(H(z))$。这使 $d\tau_s\wedge dH=0$，从 (12.3) 得物理投影仍辛。与此同时连续跑同一轨道时，每个等长计算步的物理时距都相同，因而没有针对轨道某个位置做局部细化。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 写 $m=(u,v,z)$，$z=\sqrt{\rho^2-u^2-v^2}>0$。两个偏导为 $(1,0,-u/z)$、$(0,1,-v/z)$，其叉积 $(u/z,v/z,1)$ 与 $m$ 点积为 $\rho^2/z$。因此 $\omega=-du\wedge dv/z$；因 $z$ 随位置变化，坐标的平面面积不是原形式，不能把它的守恒与原来的辛性等同。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 设 $\eta=ta x$，绕第一轴转 $-\eta$ 给 $(x,z\sin\eta,z\cos\eta)$。第二分量在零时刻导数为 $a x z$，等于 $a x(m\times e_1)_2$。用正角度 $\eta$ 则会把这个符号颠倒。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 新旧 $H$ 相差 $\delta |m|^2/2$，其梯度增量 $\delta m$ 在叉积中消失。因此精确方程不变。以第三系数为基准得到的 $a,b$ 是两项差，也完全不变，所以两个子流以及 $S_h$ 本身逐点不变。这不是一般分裂对任意拆法的保证，而是此处使用差值的结果。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 取 $r=1/\sqrt2$。第一小步转角为 $-ha r/2=-\pi/2$，把 $(r,0,r)$ 变成 $(r,r,0)$；第二小步转角为 $-hb r=-\pi/2$，变成 $(0,r,r)$；最后一步因第一分量为零而不转。$H_A+H_B$ 从 $ar^2/2=1/2$ 变为 $br^2/2=1/4$。被减掉的 $\gamma |m|^2/2$ 始终相同，所以原能量也改变。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 若 $A=0$，分裂只剩精确的 $B_h$；若 $B=0$，两个 $A_{h/2}$ 合成 $A_h$。若 $a=b=c\ne0$，减去常数 $c|m|^2/2$ 后剩 $-cm_3^2/2$，故精确运动是绕第三轴转角 $hcm_3$ 的旋转，特别是在赤道上静止。取 $\rho=1,m=(r,r,0)$、$r=1/\sqrt2$，并令 $h=\pi/(|c|r)$。两个第一轴半步角为 $-\operatorname{sgn}(c)\pi/2$（第一分量仍为 $r$），第一半步后第二分量为零，所以中间的第二轴步不转。最后在第一轴上累计转过 $-\operatorname{sgn}(c)\pi$，得到 $(r,-r,0)$，并非精确的静止解。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 有 $x=1/2,y=2,\sigma=1$，所以 $M_h=\bigl(\begin{smallmatrix}1/2&-2\\3/8&1/2\end{smallmatrix}\bigr)$。由 $\cos\theta=1/2$ 得 $\theta=\pi/3$。故离散频率为 $2\pi/3$，真频率为 $\rho\sqrt{ab}=2$，前者略大。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 写 $M_h=-I+N$，其中 $N(0,1)=(-y,0)$，$N^2=0$。于是 $M_h^k=(-1)^k(I-kN)$，初始向量变为 $(-1)^k(ky,1)$。尽管唯一的特征值 $-1$ 模长恰为一，$y$ 非零，范数线性增长。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 连续生成矩阵的特征值为 $\pm1$，单位时间流的谱半径为 $e$。离散矩阵的 $\sigma=-1$，故特征多项式为 $\lambda^2-3\lambda+1$，谱半径为 $(3+\sqrt5)/2>1$。它小于 $e$，但没有消除增长方向。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 记 $d=1-\sigma/4,c=1-\sigma/2$、$g=|a|d,k=|b|$。因为 $a,b$ 同号，$gy=kxd$，且 $c^2+\sigma d=1$。将 $M_h=\bigl(\begin{smallmatrix}c&-y\\xd&c\end{smallmatrix}\bigr)$ 代入 $M_h^T\operatorname{diag}(g,k)M_h$：交叉项为 $c(kxd-gy)=0$，两个对角项分别为 $g(c^2+\sigma d)$ 与 $k(c^2+\sigma d)$。这正是原对角矩阵。两权均正；$\sigma\uparrow4$ 时 $u$ 方向权重趋于零。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 交换复合后，直接乘得到 $M'_h=\bigl(\begin{smallmatrix}c&-yd\\x&c\end{smallmatrix}\bigr)$，其中 $c=1-\sigma/2,d=1-\sigma/4$。迹、行列式都不变，故谱相同。稳定范围内写 $g=|a|,k=|b|d$，则 $gyd=kx$；和上一题一样，交叉项消失，对角项利用 $c^2+\sigma d=1$ 还原。故新不变量为 $\frac12|a|u^2+\frac12|b|(1-\sigma/4)v^2$，退化方向与原次序不同。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**15.1。** $G$ 的方程是 $\dot q=q,\dot p=-p$，故 $P_h(q,p)=(e^{h^2}q,e^{-h^2}p)$。按括号约定 $\{H,G\}=q^2-p^2$。直接展开
$$
H\circ P_h=(e^{2h^2}q^2+e^{-2h^2}p^2)/2=H+h^2(q^2-p^2)+O(h^4),
$$
和定理的正号一致。若把共轭次序倒过来，括号符号就也会倒过来。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**15.2。** $\nabla V=q^3$、$D^2V=3q^2$，所以 $L=3q^2p^2,W=q^6$。处理前 $H_2=q^2p^2/4-q^6/24$。处理的附加项为 $-(L-W)/16$，故处理后是 $(3q^2p^2+q^6)/48=q^2p^2/16+q^6/48$。这个函数不是常数，因而不能将“系数变了”说成整个算法已是四阶。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**15.3。** 真流沿圆 $q^2+p^2=2E$ 恒速转一圈，$q^2,p^2$ 的平均均为 $E$，故 $H_2=p^2/12-q^2/24$ 的平均是 $E/24$。任一单值光滑 $G$ 的括号 $\{H,G\}$ 是沿这条圆的 $-dG/dt$，平均为零。因此两条不同能量圆上的处理后修正项平均不相等，不能同为一个常数。定理 15.2 排除四阶。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**15.4。** 先后复合为 $P_{h_2}^{-1}S_{h_2}(P_{h_2}P_{h_1}^{-1})S_{h_1}P_{h_1}$。中间的因子是 $G$ 的时间 $h_2^2-h_1^2$ 流，即 $(q,p)\mapsto(e^{\gamma(h_2^2-h_1^2)}q,e^{-\gamma(h_2^2-h_1^2)}p)$。一般不为恒等，除非平方步长相同或 $\gamma=0$。因此固定 $h$ 时的中间相消不能直接用于变步。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**15.5。** $J_{\rm ang}$ 的 Hamilton 流同时旋转 $q,p$，而 $T=|p|^2/2$ 和径向 $V(q)$ 对这个旋转均不变。故 $\{T,J_{\rm ang}\}=\{V,J_{\rm ang}\}=0$，两个子流各守恒 $J_{\rm ang}$，所以 Verlet 守恒它。由 Jacobi 恒等式，$\{\{T,V\},J_{\rm ang}\}=\{\{T,J_{\rm ang}\},V\}+\{T,\{V,J_{\rm ang}\}\}=0$。于是 $G$ 的正向流与反向流也都守恒同一量，三个映射的共轭仍守恒它。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**16.1。** $V'=q^3,V''=3q^2$，故力梯度项为 $h^3q^5/12$。首推给 $p=-h/6$，第一次漂移到 $q_m=1-h^2/12$。中推后
$$
p_m=-h/6-(2h/3)q_m^3+(h^3/12)q_m^5=-5h/6+h^3/4+O(h^5).
$$
第二次漂移给 $q=q_m+hp_m/2=1-h^2/2+h^4/8+O(h^6)$；最后一推再减 $h q^3/6$，得到 $p=-h+h^3/2+O(h^5)$。这分别与真解的四次位置项和三次动量项吻合。单步中位置对 $h$ 为偶、动量对 $h$ 为奇，也可从这些多项式更新与初值 $(1,0)$ 直接检验，所以余项能按所写奇偶再高一阶。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**16.2。** 若首个 $\mathsf A$ 来自第一段，其后的两次 $\mathsf B$ 系数合成一，平方项系数为 $1/2$，贡献 $a/2$。若首个 $\mathsf A$ 来自中段，之后只有最后一次 $\mathsf B$ 半步，平方项系数为 $(1/2)^2/2=1/8$，贡献 $(1-2a)/8$。合计 $a/4+1/8$。匹配真流的 $1/6$ 必须有 $a=1/6$。额外的 $\mathsf C=[\mathsf A,[\mathsf A,\mathsf B]]$ 只含两个 $\mathsf A$ 的混合单词，无法修补这个只有一个 $\mathsf A$ 的系数。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**16.3。** 近似误差只通过 $h^3/36$ 的系数进中间动量，故该处状态误差为 $O(h^5)$。余下固定个数的小漂移、小踢步在紧集邻域上一致 Lipschitz，把它传到步末仍为 $O(h^5)$；再叠加精确规则的误差即可。若误差方向取 $h^2(-q_2,q_1)$，它符合大小要求，却不是某个标量势的梯度，因为雅可比反对称。位置固定的动量更新 $(q,p)\mapsto(q,p+F(q))$ 辛当且仅当 $DF$ 对称，这是拉回标准辛形式的直接条件；原精确踢步的雅可比是对称的，附加反对称项使中踢步不辛，和其它辛子映射复合也不能恢复辛性。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**16.4。** 对此振子，$W=q^2$；两端动量推为 $p\mapsto p-aq$（$a=h/6$），中间参数为 $k=2h/3-h^3/36$，两次漂移长度为 $b=h/2$。中间的漂、推、漂矩阵是
$$
\begin{pmatrix}1-bk&2b-b^2k\\-k&1-bk\end{pmatrix}.
$$
两端各乘一次参数 $a$ 的下三角推矩阵，迹的一半为 $1-bk-a(2b-b^2k)=1-h^2/2+h^4/24-h^6/864$。它与 $\cos h$ 的差的首项是 $h^6/4320$。小 $h>0$ 时有椭圆谱 $e^{\pm i\theta_h}$，且 $\theta_h/h\to1$，由余弦中值定理先得 $\theta_h-h=O(h^5)$，再用介值角的 $\sin$ 为 $h+O(h^3)$，得到 $\theta_h-h=-h^5/4320+O(h^7)$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**16.5。** $\{T,V\}=-p q^3$，故 $G=pq^3/12$。其方程为 $\dot q=q^3/12$、$\dot p=-p q^2/4$。由 $d(q^{-2})/dt=-1/6$（$q=0$ 可单独处理），得到
$$
\Phi_G^t(q,p)=\left(\frac{q}{\sqrt{1-tq^2/6}},\ p(1-tq^2/6)^{3/2}\right).
$$
第二项可代入验证，也满足 $pq^3$ 沿流恒定；$q=0$ 时公式保持原点的这一条坐标直线不动。对 $t=h^2$，须有 $1-h^2q^2/6>0$，可在任意固定紧集内取足够小的 $h$ 实现。反向 $t=-h^2$ 时对所有实 $q$ 分母为正；在正向定义域上先正向再反向，恰回到原状态。

</div>


## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解 17.1。** 唯一竖段的横坐标是 $1/2$，故 $\int x^2dy=1/4$。两横段的纵坐标依次是 $0,1$，长度各为 $1/2$，故 $\int y^2dx=1/2$。所以
$$
e_A=\frac18-\frac16=-\frac1{24},\qquad
e_B=\frac14-\frac16=\frac1{12}.
$$
平方积分分段为 $\int_0^{1/2}x^2dx=1/24$、$\int_0^1(1/2-y)^2dy=1/12$、$\int_{1/2}^1(x-1)^2dx=1/24$，总和 $1/6$。除以四正是 $e_A+e_B=1/24$。两个缺陷允许异号，它们的和依然严格为正。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解 17.2。** 第 $j$ 个小步由位于对角线上的点出发，结束时两个累计量各增 $t_j$。在该步内设标准单元坐标为 $(X,Y)$，则 $x-y=t_j(X-Y)$、$dx+dy=t_j(dX+dY)$。因此它对平方积分贡献 $t_j^3/6$，由（17.3）得
$$
e_A+e_B=\frac1{24}\sum_{j=1}^N t_j^3\ge\frac1{24N^2}.
$$
因为 $t\mapsto t^3$ 在正轴严格凸，等号只在所有 $t_j=1/N$ 取得。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解 17.3。** 将路径反向，增量序列变成原序列的逆序且每个增量变号。旋转 $(x,y)\mapsto(1-x,1-y)$ 也把增量变号，因此合成后从 $(0,0)$ 出发，得到原增量的逆序。回文条件保证这个逆序仍是原来的序列。故对竖段积分，把路径用该变换重写，得到 $\int x\,dy=\int(1-x)\,dy=1-\int x\,dy$，即 $\int x\,dy=1/2$。同理横段积分也为 $1/2$。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解 17.4。** 去掉零段后，首段从 $(0,0)$ 出发。若它是长度 $a>0$ 的横段，则 $y=0$，而它的横中点是 $a/2>0$，不能满足中点恰在对角线上的按段等号条件。事实上该积分为 $a^3/3$，比 $a^3/12$ 多 $a^3/4$。竖段同理。其他各段仍有非严格下界，因此全程总和严格大于按段立方和下界，再应用凸性也不能恢复等号。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解 17.5。** 本章把误差定义为分裂步读数减真流读数。由（17.4），两个坐标的三次项就是
$$
(\Delta q,\Delta p)=h^3(2e_Bp,-2e_Aq)+O(h^4).
$$
在给定初值处，三阶系数分别是 $2e_B,-2e_A$。它们的最大绝对值至少为 $|e_B|+|e_A|\ge e_B+e_A$，而后者由（17.3）不小于题设下界。于是至少有一个坐标真有三次误差，尽管另一个坐标的系数有可能为零。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解 18.1。** 这里 $d=\sqrt3/4,k=1/(2\sqrt3)$。初始 $q=0$，首踢不改动量，所以状态仍是 $(0,1)$；漂移后是 $(\sqrt3/4,1)$；末踢后
$$
p=1-\frac{4}{2\sqrt3}\frac{\sqrt3}{4}=\frac12 .
$$
（18.1）第二列在相位 $\pi/3$ 正是 $(\sqrt3/4,1/2)^{\mathsf T}$。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解 18.2。** 用 $\sin z=z-z^3/6+z^5/120+O(z^7)$ 与 $\tan s=s+s^3/3+2s^5/15+O(s^7)$，得
$$
d=h-\frac{\omega^2h^3}{6}+\frac{\omega^4h^5}{120}+O(h^7),\qquad
k=\frac h2+\frac{\omega^2h^3}{24}+\frac{\omega^4h^5}{240}+O(h^7).
$$
漂移总时间为 $d$，故相对 $h$ 的三次偏差为 $-\omega^2h^3/6$；踢步总时间是 $2k$，偏差为 $+\omega^2h^3/12$。由于 $\omega>0$，这些三次系数均非零，故对应函数在任何含小步的区间上不可能是固定系数乘 $h$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解 18.3。** 精确矩阵为 $-I$，其右上角是零，因而若用三剪切表示，必须 $d=0$。但矩阵乘式中的对角项从而是 $1$，不可能为 $-1$。把时间等分，子段相位为 $\pi/2$，由（18.2）每段用 $d=k=1/\omega$。代入剪切乘积得
$$
\begin{pmatrix}0&1/\omega\\-\omega&0\end{pmatrix},
$$
其平方为 $-I$，且两个相同子段的三个子时间都为正。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解 18.4。** 两相位分别是 $\pi/4,\pi/2$，故
$$
D_h=\operatorname{diag}(\sqrt2/2,\,1/2),\qquad
B_h=\operatorname{diag}(\sqrt2-1,\,2).
$$
逐段计算，首踢得 $p=(1-\sqrt2,-2)$；漂移后 $q=(\sqrt2/2,0)$，末踢得到 $p=(-\sqrt2/2,-2)$。初始能量为 $(1+4)/2=5/2$；末态动能为 $(1/2+4)/2=9/4$，势能为 $(1/2+0)/2=1/4$，所以总能量不变。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解 18.5。** 在 $\omega=0$ 处，把 $\sin(h\omega)/\omega$ 按极限定义为 $h$，把 $\omega\tan(h\omega/2)$ 定为 $0$。这正好把零频模态的两次踢步都变成恒等，保留一次 $q\leftarrow q+hp$。该模态的精确方程是 $q'=p,p'=0$，所以匹配。非零模态仍由（18.2）精确；所有模态的剪切系数实对称，楔积中非标准项成对抵消，即使踢步矩阵在零方向只半正定，也不影响辛性。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解。** 交叉偏导为 $\partial_{I_2}\alpha_1=1=\partial_{I_1}\alpha_2$，故辛。取 $S=I_1^2+I_1I_2+\tfrac32 I_2^2$，它的梯度恰为 $\alpha$。相应 Hamilton 方程使 $I$ 不动，并在时间一把两个角度加上 $\alpha$。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 解。** 映射没有更改任何 $I_i$，只把 $\theta_1$ 加上 $I_2$。代入得
$$
\Psi^*\omega=(d\theta_1+dI_2)\wedge dI_1+d\theta_2\wedge dI_2
=\omega+dI_2\wedge dI_1 .
$$
余项非零，例如在 $(\partial_{I_2},\partial_{I_1})$ 上取值 $1$，所以不辛。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解。** 写映射为 $\Psi(\theta_1,\theta_2,I_1,I_2)=(\theta_2,\theta_1,I_2,I_1)$。新的两个作用量分别等于原先的，恰在 $I_1=I_2$ 时成立。拉回把 $d\theta_1\wedge dI_1$ 与 $d\theta_2\wedge dI_2$ 互换，因而总和不变；$I_1+I_2$ 也不变。该和作为 Hamilton 量时，$\dot\theta_1=\dot\theta_2=1$、$\dot I=0$，任意时间都把两个角度加上同一常量，且不交换作用量。只取一个 $I_1\ne I_2$ 的点就能排除把 $\Psi$ 当成这样的流，时间随状态改变也不行。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解。** 频率为 $F'(I)=I$，所以等效物理时间是 $\tau(I)=\alpha(I)/I=h+h^3I$（选给定的未折回相位）。积分相位得 $S_h(I)=\tfrac h2 I^2+\tfrac{h^3}3 I^3$，时间一的角位移是 $S_h'(I)=\alpha(I)$。真实流每个时间 $h$ 前进 $hI$；两边保持 $I$，所以每步差均为 $h^3I^2$，合计 $mh^3I^2$。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 解。** 在去掉从圆心向左的半径后取角度 $t\in(-\pi,\pi)$。由 $x=r\cos t,y=r\sin t$ 微分，有 $-y\,dx+x\,dy=r^2\,dt$，所以 $S(I)=t$ 在该域的梯度为给定 $\alpha$。但整条逆时针小圆上 $\int\alpha\cdot dI=\int_0^{2\pi}dt=2\pi$。任何另一个全局实值提升只加某个固定 $2\pi k$，其闭路积分是 $2\pi k\cdot\int dI=0$。因此不存在生成此映射的全局只依赖作用量的势。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 解。** 在（20.2）中 $F'(I_s)=I_s$，积分用到 $\int_0^1s(1-s)\,ds=1/6$，所以精确方程为
$$
2\tan(\alpha/2)=hI\left(1-\tfrac23\sin^2(\alpha/2)\right).
$$
展开得 $\alpha+\alpha^3/12=hI-hI\alpha^2/6+O(h^5)$，因为 $\alpha=hI+O(h^3)$。代入三阶项，$\alpha=hI-h^3I^3/4+O(h^5)$。它仅依赖一个作用量，按命题 19.1 辛。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 解。** 第一条为 $2\tan(\alpha_1/2)=h\omega$，故 $\alpha_1=2\arctan(h\omega/2)$。第二条为 $2\tan(\alpha_2/2)=hI_2(1-\tfrac23\sin^2(\alpha_2/2))$。小相位分支分别只看到本模式的作用量或常频率，因此交叉导数全为零。真实第一相位为 $h\omega$。对 $h\omega>0$，$\arctan x<x$（其导数 $1/(1+x^2)<1$ 对 $x>0$），所以 $\alpha_1<h\omega$；负值由奇性反向，不等仍成立。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 解。** 写 $Q=I_1+I_2$。因 $F_1=F_2=Q$，小相位相等；精确方程为 $2\tan(\beta/2)=hQ(1-\tfrac23\sin^2(\beta/2))$。与单模式的计算相同，$\beta(Q,h)=hQ-h^3Q^3/4+O(h^5)$。因为两个偏导都等于 $\partial_Q\beta$，辛性并不只在截断近似上成立。若 $Q_*$ 为所考察区间内一点，则 $S_h(I_1,I_2)=\int_{Q_*}^{I_1+I_2}\beta(s,h)\,ds$ 的两个偏导各为 $\beta(Q,h)$；它的时间一流就是此步。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 解。** 两项三阶偏导分别是 $\partial_{I_2}b_1=-I_2^2/4-I_1^2/6$ 和 $\partial_{I_1}b_2=-I_1^2/4-I_2^2/6$。在 $(1,2)$ 的差为 $(1-4)/12=-1/4$，而一次相位的偏导相消。按（19.3）约定方向，所以偏差为 $\big[-h^3/4+O(h^5)\big]\,dI_2\wedge dI_1$。非零的主项控制充分小的非零步长；改角度提升只加常数 $2\pi$ 的整数倍，不改变任何偏导。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 解。** 在（20.2）中把 $h$ 和所有 $\alpha_i$ 同时变号，正切变号，弦上的 $I_s$ 不变。因此唯一的小角分支满足 $\alpha(I,-h)=-\alpha(I,h)$。第一步仍保持原 $I$，第二步按同一组作用量选择反角，故旋转复合为恒等。这个论证只要求步长反号时相位反号，没有要求 $\partial_{I_2}\alpha_1=\partial_{I_1}\alpha_2$。例 20.2 的三阶偏差正是关于 $h$ 的奇函数，所以可逆和不辛可以同时发生。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

记 $a=h\omega/2$。二维直接求逆得到
$$
 C_h(K)=\frac1{1+a^2}\begin{pmatrix}1-a^2&-2a\\2a&1-a^2\end{pmatrix}.
$$
由半角公式，这正是角 $\theta=2\arctan a$ 的平面旋转（连续取零步的角零）。在 $h\to0$，$\arctan a=a-a^3/3+O(a^5)$，故 $\theta=h\omega-h^3\omega^3/12+O(h^5)$，首个三阶误差为 $-h^3\omega^3/12$。矩阵仍为精确正交矩阵，角度误差不意味着范数损失。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

由于 $B$ 为常值，中点求解不再必要，数值一步为 $C_h(K)L C_h(K)^\mathsf T$，精确一步为 $e^{hK}L e^{-hK}$（直接微分满足交换子方程）。两种共轭矩阵都正交，故谱相同。由 (21.3)，$C_h(K)=I+hK+h^2K^2/2+O(h^3)$，指数矩阵有同样展开；两个共轭表达的二阶展开都为
$$
 L+h[K,L]+\tfrac12h^2[K,[K,L]]+O(h^3).
$$

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

记 $F=[B(L),L]$，为对称矩阵。平方再取迹得到
$$
 \operatorname{tr}(L+hF)^2-\operatorname{tr}L^2
 =2h\operatorname{tr}(LF)+h^2\operatorname{tr}(F^2)
 =h^2\|F\|_F^2.
$$
其中 $\operatorname{tr}(LF)=\operatorname{tr}(LB(L)L-L^2B(L))=0$，用了迹循环性。只要 $F\ne0,h\ne0$，差值严格为正，所以 Euler 步破坏谱不变量。而 (21.4) 为精确正交共轭，迹平方始终完全保持，不能把 Euler 步的二次差值当成这一方法的守恒误差。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

有 $B(X)-B(Y)=[D,X-Y]$，由 $\|DX\|_F,\|XD\|_F\le\|D\|_2\|X\|_F$，得 Lipschitz 常数可取 $\kappa=2\|D\|_2$。定理 21.3 的压缩因子至多 $2|h|R\|D\|_2$，故 $2|h|R\|D\|_2<1$ 是保证闭球内唯一解的充分条件。若 $D=0$ 则交换子恒零，任何步长都为恒等步；上述条件不是对一般给定输入的必要条件。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

每一步都用同一 $Q=C_h(K)$ 共轭，直接归纳得到 $Q^nL_0(Q^\mathsf T)^n$。令精确一步矩阵为 $E=e^{hK}$，二者均正交且 $\|Q-E\|_F=O(h^3)$。望远镜恒等式
$$
 Q^n-E^n=\sum_{j=0}^{n-1}Q^{n-1-j}(Q-E)E^j
$$
及正交因子范数一给 $\|Q^n-E^n\|_F\le n\|Q-E\|_F=O(Th^2)$。再拆开两次共轭结果的差，得到上界 $2\|L_0\|_F\|Q^n-E^n\|_F=O(h^2)$。这是常系数情形的独立误差估计。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

计算得到 $K=[D,X]=\begin{pmatrix}0&u\\-u&0\end{pmatrix}$。于是 $[K,X]=\begin{pmatrix}2u^2&2u\\2u&-2u^2\end{pmatrix}$，由 (22.4) 新旧差为此矩阵乘 $h$。迹增益为 $\operatorname{tr}(D(L_+-L_-))=h(4u^2-2u^2)=2hu^2$，与 $h\|K\|_F^2=2hu^2$ 一致，对正步长非负且只在 $u=0$ 时为零。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

由定理 22.1 的代数分解 $L_+=QL_-Q^\mathsf T$，$Q$ 正交，所以 $\det(zI-L_+)=\det(Q(zI-L_-)Q^\mathsf T)=\det(zI-L_-)$。内部中心 $X$ 一般不与端点正交相似。取 $D=\operatorname{diag}(1,0)$、$X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，则 $K=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，$KXK=X$。两个端点的算术中点为 $(1-h^2/4)X$，之差为 $2h\operatorname{diag}(1,-1)$，故端点皆为迹零矩阵，特征值为 $\pm\sqrt{(1-h^2/4)^2+h^2}=\pm(1+h^2/4)$。若 $h\ne0$，这不同于中心 $X$ 的 $\pm1$，所以中心变量并非同谱的中间态。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

若 $D=cI$，对任意对称矩阵 $X$ 都有 $K(X)=[cI,X]=0$。第一式化为 $L_-=X$，第二式给 $L_+=X=L_-$，所以任意初态都静止，包括非对角初态。全体矩阵都与 $D$ 交换，此时由 $[D,L_\infty]=0$ 并不能推出 $L_\infty$ 是对角矩阵。因此对角元互异的假设正是把交换子零条件转成对角条件的一步。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

初始谱为 $\{1,-1\}$，初始迹量 $\operatorname{tr}(DL_0)=0$。对固定充分小的正步长，定理 22.3 给极限为两个谱值的某个对角排列。两个可能矩阵分别为 $\operatorname{diag}(1,-1)$、$\operatorname{diag}(-1,1)$，对应迹量分别是一与负一。由 (22.5)，迹量从零起不减，故不可能趋于负一；唯一剩余候选为 $\operatorname{diag}(1,-1)$。这里已由谱守恒、收敛定理和精确单调性确定极限，无需逐步解出中心变量。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

在一组将 $D$ 对角化的正交基中，$\operatorname{tr}(DL_j)=\sum_i\delta_i(L_j)_{ii}$。由于全部 $L_j$ 与初始矩阵同谱，$\|L_j\|_2=M$，对任意单位向量 $v$ 都有 $|v^\mathsf TL_jv|\le M$，故各对角元绝对值至多 $M$。于是 $\operatorname{tr}(DL_j)\le M\sum_i|\delta_i|$。将 (22.5) 从零步到 $N-1$ 步相加，左边为 $h\sum_{j=0}^{N-1}\|[D,X_j]\|_F^2$，右边为 $\operatorname{tr}(DL_N)-\operatorname{tr}(DL_0)$，被所列常数控制。因为每项非负，取 $N\to\infty$ 得无穷级数的上界，不需要 $D$ 对角元互异。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解 23.1。** 当 $Q=0$，(23.1) 的右端正是 $L((x+y)/2)+c=f((x+y)/2)$。对二次或更低次的 $H$，精确地有 $H(y)-H(x)=\nabla H((x+y)/2)^\mathsf T(y-x)$。中点步使 $y-x$ 等于 $hJ\nabla H((x+y)/2)$；因 $J$ 反对称，点积为零。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解 23.2。** $g=(q^2,p)^\mathsf T$，$f=(p,-q^2)^\mathsf T$。故 $A_h=\left(\begin{smallmatrix}1&-h/2\\hq&1\end{smallmatrix}\right)$，$D_h=1+h^2q/2$。利用逆矩阵乘以 $f$，有
$$
g^\mathsf T A_h^{-1}f
=\frac{q^2(p-hq^2/2)+p(-hqp-q^2)}{D_h}
=-\frac{h(q^4/2+qp^2)}{D_h}.
$$
因此 $\widetilde H_h=p^2/2+q^3/3-h^2(q^4+2qp^2)/(6D_h)$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解 23.3。** 在起点 $D_h=3/2$，由 (23.2) 得增量 $(-1/3,-2/3)$，终点为 $(2/3,-2/3)$。原能量由 $1/3$ 变为 $26/81$，差是 $-1/81$。起点修正项扣去 $1/9$，终点扣去 $8/81$，两端修正能量皆为 $2/9$。终点 $D_h=4/3$，由 (23.3) 得通常面积的 Jacobian 是 $(4/3)/(3/2)=8/9$，这也具体说明了带权面积和通常面积不同。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解 23.4。** $f=((1+z)p,-q^2,0)^\mathsf T$，所以 $A_h$ 的末行是 $(0,0,1)$，左上二阶子块为 $\left(\begin{smallmatrix}1&-h(1+z)/2\\hq&1\end{smallmatrix}\right)$。因此 $D_h=1+h^2(1+z)q/2$。在关系 $A_h\delta=hf(x)$ 的末行得到 $\delta_z=0$，与 $J$ 的零方向一致。只要 $D_h$ 在起、终点均不为零，三维带权体积的公式依然适用，不要求 $J$ 非退化。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解 23.5。** 假设 $A_{-h}(y)=I+\tfrac h2f'(y)$ 也可逆。由 (23.3) 正向导数可逆，逆函数定理给局部微分同胚。交换 $x,y$ 及 $h,-h$，得反向方程；它在终点附近依连续性有唯一解，且在 $y$ 处解为 $x$，所以局部逆是 $\Phi_{-h}$。若 $A_{-h}(y)$ 奇异，则在假定正向方程正常的前提下，(23.3) 使 $D\Phi_h(x)$ 奇异，不可能是局部光滑微分同胚。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解 24.1。** 将平方差分别拆成 $(X_i-x_i)(X_i+x_i)$ 和 $(X_j-x_j)(X_j+x_j)$。代入后两项都有公因子 $\tau a_i a_j$，其中括号内的化简是
$$
(X_jx_k+x_jX_k)(X_i+x_i)
-(X_ix_k+x_iX_k)(X_j+x_j)
=(X_k-x_k)(x_jX_i-x_iX_j).
$$
而 $D_{ij}=x_j(X_i-x_i)-x_i(X_j-x_j)$ 给 $-\tau(X_kA+x_kB)$，$D_{ij}=X_j(X_i-x_i)-X_i(X_j-x_j)$ 给 $-\tau(X_kB+x_kA')$。将两式分别乘以 $X_k,x_k$ 后相减，$X_kx_kB$ 恰好抵消，故 $(X_k-x_k)D_{ij}=-\tau(X_k^2A-x_k^2A')$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解 24.2。** 由逆惯量确得 $a=(1,1,-2)$。原动能为 $(3x_1^2+x_2^2+2x_3^2)/2$，起点取二，终点三个分量平方都是 $16/25$，因此取 $48/25$。$F_{31}^{(h)}=(x_3^2+2x_1^2)/(1+x_2^2/8)$，起点为 $2/(9/8)=16/9$，终点为 $(48/25)/(27/25)=16/9$。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解 24.3。** 首式给 $X_1=x_1=c$。令 $v=(x_2,x_3)^\mathsf T$，$V=(X_2,X_3)^\mathsf T$，$M=\tau bc\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$。其余两式给 $V-v=M(V+v)$，即 $V=(I-M)^{-1}(I+M)v$。$I-M$ 可逆，且 $M^\mathsf T=-M$，故 $(I-M)^\mathsf T(I-M)=(I+M)^\mathsf T(I+M)=I-M^2$。又因这些矩阵相互可交换，Cayley 矩阵的转置乘它自己是恒等矩阵，因此 $\|V\|^2=\|v\|^2$。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解 24.4。** 沿方程求导给 $(\sum_i d_i x_i^2)'=2x_1x_2x_3\sum_i d_i a_i$。若后一个和为零，显然守恒；若非零，以三个分量均非零的点作初值，一开始的导数非零，不是对每条解的守恒量。条件在 $(d_1,d_2,d_3)$ 空间切出二维平面。$A_{12}$ 与 $A_{23}$ 都满足条件，其第一和第三系数分别为 $a_2$ 与 $-a_2$，在另一个量中均为零，故它们线性独立而构成基。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解 24.5。** 线性系统矩阵对角元全为一，非对角位置 $(i,j)$ 的元素为 $-\tau a_i x_k$，其中 $i,j,k$ 各异。三项换位贡献二次项，两项三循环贡献相同的三次项，所以行列式为
$$
1-\tau^2(a_1a_2x_3^2+a_2a_3x_1^2+a_3a_1x_2^2)
-2\tau^3a_1a_2a_3x_1x_2x_3.
$$
给定数据下，前两项之和为 $19/16$，三次项在正负 $\tau$ 下为 $1/16$ 和 $-1/16$，故两个值是 $5/4$ 与 $9/8$。上一章抵消 Jacobian 所用的是 $D_{-h}(x)=D_h(x)$；此例该条件不成立，不能凭同一证明得到相同密度。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解 25.1。** 方程变为 $\Psi(z)-z=r$，所以 $\Psi$ 是平移。$Dr=0$，(25.1) 给出零亏损；直接看，$D\Psi=I$，任意两条切向量的 $\Omega$ 配对也原样保留。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解 25.2。** 第一张图将 $dq\wedge dp$ 拉回到 $dq\wedge(dp+\epsilon g'(q)dq)=dq\wedge dp$，辛亏损为零。第二张图拉回为 $(1+\epsilon)dq\wedge dp$，故亏损是 $\epsilon\,dq\wedge dp$（矩阵 $\epsilon J$）。两张都是微分同胚，但一个侧向剪切，一个改变相空间面积。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解 25.3。** 记 $\beta=h/2$。从 $z=0$ 出发，$(I-\beta J)y=(\epsilon,0)$，于是
$$
y=\frac{\epsilon}{1+\beta^2}(1,-\beta),\qquad
H(y)-H(0)=\frac{\epsilon^2}{2(1+\beta^2)}.
$$
也可在 (25.3) 中取 $\nabla H(m)=y/2$。常残差的导数为零，辛亏损为零；这里却改变了原 Hamilton 量的数值，两种要求不是同一个条件。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解 25.4。** 对足够小 $h$，$1-|h|L/2\ge1/2$，故近似输出距精确中点输出至多 $2C|h|^3$。精确中点一步距真解也是 $O(|h|^3)$：展开 $d=hX_H(z+d/2)$ 得 $d=hX_H(z)+\frac12h^2DX_H(z)X_H(z)+O(|h|^3)$（在向量场有足够光滑度、通常取 $H\in C^3$ 时），与真流二阶展开相同。由三角不等式，局部误差仍是 $O(|h|^3)$。然而取 $H=0$ 并把正文振荡残差例的 $\epsilon$ 换成 $|h|^3$，在 $q=0$ 仍有固定的面积亏损矩阵 $J/2$，所以不能从值的阶数推出辛亏损的阶数。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解 25.5。** 在中点坐标中，$Ds=\operatorname{diag}(a,b)$，所以 $JDs+(Ds)^{\mathsf T}J=(a+b)J$。输入坐标是 $(u,v)-s(u,v)/2$，两对角项分别为 $1-a/2$、$1-b/2$，按假设都非零，故可用中点判据。没有亏损当且仅当 $b=-a$。此时取 $U(u,v)=auv$ 就有 $s=(\partial_v U,-\partial_u U)$。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解 26.1。** $P_1(ib)=1+2ib$，模方是 $1+4b^2$。$P_2(ib)=1-2b^2+2ib$，模方是 $(1-2b^2)^2+4b^2=1+4b^4$。两轮的能量误差少两个 $b$ 的幂，但对非零 $b$，二者仍向同一方向漂移。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解 26.2。** 代入 (26.3) 得
$$
Q_3(ib)=\frac{-4b^4+4b^8}{1+b^2}=-4b^4(1-b^2),\qquad
Q_4(ib)=\frac{-4b^6+4b^{10}}{1+b^2}=-4b^6(1-b^2).
$$
二者在给定范围都是负的，首项分别是 $-4b^4$ 与 $-4b^6$。四轮比三轮在每步少两个 $b$ 的幂，方向仍为衰减。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解 26.3。** 对 $k\ge1$、$0<|b|<1$，(26.3) 给出 $|Q_k(ib)|\le \delta:=8|b|^{k+1}$。要求 $N\delta\le\epsilon/2$。此时若 $g_k\ge1$，则 $g_k^N-1\le e^{N\delta}-1\le2N\delta$，最后一步用 $e^x-1\le2x$ 对 $0\le x\le1/2$ 成立。若 $g_k\le1$，由 $(1-\delta)^N\ge1-N\delta$ 得 $1-g_k^N\le N\delta$。所以可取任何 $k\ge1$ 且
$$
k+1\ \ge\ \frac{\log(16N/\epsilon)}{\log(1/|b|)}.
$$

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解 26.4。** $B^2=0$，故 (26.1) 的一轮残差恒为零，或者直接算 $(I-B)^{-1}(I+B)=(I+B)^2=I+2B=P_1(B)$。对 $H=p^2/2$，$A(q,p)=(p,0)$，一步是 $(q+hp,p)$，这又恰好是原微分方程的真流。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解 26.5。** 一轮正步是 $I+2bJ$，负步是 $I-2bJ$，合成得到 $I-4b^2J^2=(1+4b^2)I$。所以最后状态是 $(1+4b^2)z$，非零初值确实没有回来。对精确中点，正步为 $(I-bJ)^{-1}(I+bJ)$，负步把两个因子交换，且它们都由 $J$ 生成而彼此交换，合成恒等。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 常系数 $\alpha$ 的边积分是 $\alpha(Q-q)$。求生成函数两端导数，得到 $p=(Q-q)/h+\alpha$、$P=(Q-q)/h+\alpha$。因此 $\pi=\Pi=(Q-q)/h$，每一步 $Q=q+h\pi$，物理动量保持不变。常磁势只有正则坐标的平移效应，没有磁力。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 对一条边令 $m=(q+Q)/2$、$\Delta=Q-q$。二项式展开给 $Q^4-q^4=4m^3\Delta+m\Delta^3$，故中点项减精确项为 $E=-m\Delta^3$。左边的公共端点是 $Q$，其贡献 $\partial_QE=-\Delta^3/2-3m\Delta^2$ 在 $(q,Q)=(-h,0)$ 等于 $h^3$。右边的公共端点是 $q$，其贡献 $\partial_qE=-\Delta^3/2+3m\Delta^2$ 在 $(q,Q)=(0,h)$ 也等于 $h^3$。精确端点差的前后导数抵消，动能项在等步长下也抵消，故只剩 $2h^3$。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** $dp_i=d\pi_i+d\alpha_i$，于是
$$
\sum_i dq_i\wedge dp_i=\sum_i dq_i\wedge d\pi_i+
\sum_i dq_i\wedge d\alpha_i
=\sum_i dq_i\wedge d\pi_i-d\alpha .
$$
第二个等号用 $d(\alpha_i dq_i)=d\alpha_i\wedge dq_i$ 和一形式反交换。把 $\pi$ 误当正则坐标会遗漏 $-\beta$，磁场非零时不能省去。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** (27.3) 两式相减，因权重为 $s$ 与 $1-s$，恰得
$$
\Pi-\pi=\int_0^1\beta_{q+s\Delta}(\,\cdot\,,\Delta)\,ds
          -\tfrac h2\bigl(\nabla V(q)+\nabla V(Q)\bigr).
$$
由端点隐函数式，$\Delta=h\pi+O(h^2)$，所以积分为 $h\beta_q(\,\cdot\,,\pi)+O(h^2)$，势项为 $-h\nabla V(q)+O(h^2)$。新的动量增量的一阶项正是连续方程的右端乘 $h$。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** 反步以 $Q$ 为第一端、$q$ 为第二端，因生成函数反号，其第一端动量 $-D_1L_{-h}(Q,q)$ 等于 $D_2L_h(q,Q)=P$，第二端动量等于原来的 $p$。两端分别减同一位置的磁势，故物理动量也恢复。若 $\Phi_h(y)=y+h f(y)+h^2g(y)+O(h^3)$，则
$$
\Phi_{-h}(\Phi_h(y))=y+h^2(2g(y)-Df(y)f(y))+O(h^3).
$$
恒等性迫使 $g=Df\,f/2$，恰与连续方程的二阶 Taylor 系数相同。

</div>

## 第二十八章

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 由 $J^2=-I$，$ (I+aJ)^{-1}=(I-aJ)/(1+a^2)$，所以
$$
(I-aJ)(I+aJ)^{-1}
=\frac{1-a^2}{1+a^2}I-\frac{2a}{1+a^2}J.
$$
两系数的平方和为一，分别是转角 $-2\arctan a$ 的余弦与正弦，行列式为一。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** 连续方程给 $d(J\pi/B)/dt=J(-BJ\pi)/B=\pi=\dot q$，故 $q-J\pi/B$ 不动。离散方程给 $Q-q=J(\Pi-\pi)/B$，同一个圆心保持。由于 Cayley 保 $|\pi|$，数值点距该中心一直为 $|\pi|/|B|$。在圆上精确流由动量转角确定位置，设 $-Bt_{\mathrm{eff}}=-2\arctan(hB/2)$，得到 $t_{\mathrm{eff}}=2\arctan(hB/2)/B$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** $a=hB/2=1$，旋转矩阵为 $-J$，故 $\Pi=(0,-1)$。$Q=q+h(\pi+\Pi)/2=(1,-1)$。原圆心为 $q-J\pi=(0,-1)$，新圆心也为 $Q-J\Pi=(0,-1)$。数值转角是 $-\pi/2$；连续时间二转角是 $-2$ 弧度，方向相同，数值转过的绝对角度较小。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 第一次半步得动量 $(-1/2,0)$；$a=hB/2=1$，磁步把它旋转为 $(0,1/2)$，位置从 $(1,0)$ 到 $(3/4,1/4)$。再扣 $\nabla V(Q)/2$，最终动量为 $(-3/8,3/8)$。初始能量为 $1/2$，最后为
$$
\tfrac12\bigl(|Q|^2+|\Pi|^2\bigr)
=\tfrac12(5/8+9/32)=29/64\ne1/2 .
$$
这不与辛性冲突：保的是 (27.4)，不是精确保这一个能量函数。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 连续与离散点在半径 $R=|\pi_0|/|B|$ 的同一个圆上，两者的相角差为 $\delta=n(-2\arctan(hB/2)+hB)$。故位置误差是弦长 $2R|\sin(\delta/2)|$。在 $T=nh$ 固定时，$\delta=TB^3h^2/12+O(h^4)$，所以弦长首项为 $T|\pi_0|B^2h^2/12$（余项 $O(h^4)$）。半径的精确保留并没有消除这项二阶相位误差。

</div>

## 第二十九章

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 因为 $X(u)\perp u$，式 (29.1) 两边与 $x+x_+$ 作内积给 $|x_+|^2-|x|^2=0$。令 $r=|x+x_+|/2$、$\delta=(x_+-x)/2$，则 $x_\pm$（将旧点记为 $x_-$）是 $ru\pm\delta$。归一化方向在两端互为对径时没有定义，而此时弦也没有唯一的球面中点可选；不能再用同一条方程。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 沿任意切向 $v$ 求导，$\delta$ 的环境导数是 $a(-v_3u-u_3v)$，切向投影为 $-au_3v$。所以 $\operatorname{div}\delta=-2au_3$，面积差为 $-4au_3\sigma$，并非恒零。另一方面 $|\delta|\le|a|<1$、$\delta\perp u$，所以 (29.2) 的两个端点仍为单位向量。它说明保半径不蕴含保面积。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** 两端的第三坐标差为零，因 $X(u)=\nu u\times e_3$ 无第三分量，故运动留在赤道。将旧点转到 $(1,0,0)$、新点写成 $(\cos\theta,\sin\theta,0)$，小步长时 $u=(\cos(\theta/2),\sin(\theta/2),0)$。沿赤道正向切向，弦差系数为 $2\sin(\theta/2)$，右侧系数是 $-h\nu$。故
$$
\theta=-2\arcsin(h\nu/2)=-h\nu-h^3\nu^3/24+O(h^5).
$$
对正小步长，旋转方向与连续转角 $-h\nu$ 相同，但其绝对转角更大。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 写 $m=(x+x_+)/2=ru$。对称性使二次型之差等于 $(Km)\cdot(x_+-x)=hr(Ku)\cdot(u\times Ku)=0$。把 $K$ 改为 $K+\gamma I$ 只增加平行于 $u$ 的梯度，不改变叉积，离散步不变；在单位球面上这也只是让能量整体加常数 $\gamma/2$。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 计算 $X(u)=u\times\nabla H(u)=(-54,96,-30)/343$，三个坐标都不为零。记 $\delta=hX(u)/2$；三次乘积在 $ru+\delta$ 与 $ru-\delta$ 的差恰为 $2r^2\nabla H(u)\cdot\delta+2\delta_1\delta_2\delta_3$。第一项为零，第二项在非零 $h$ 时不为零。对足够小的 $h$，该参数给出实际中点步而非另一个远分支，因 $F_-$ 此时是微分同胚。

</div>

## 第三十章

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 因 $v=0$，右侧变为 $2[A_V,w]$，它可能非零，因为 $i$ 分量的速度可以依赖 $V$ 正在改变的别的向量。所以同因子的检验无法覆盖来自不同因子的两条变分；要证辛性，须用 (30.2) 处理全部切向并让总和相消。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 每个 $X_i$ 只依赖 $u_i$，所以 $F_{\pm,i}$ 也只依赖自身分量。近恒等反解逐因子独立，实际更新就是各单球面更新的乘积。每个更新都保持自己的面积，其他因子又不影响它，作用于乘积后各 $\sigma_i$ 分别保持。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 每条耦合边为两处速度之和贡献 $\kappa_i(u_i\times u_{i+1}+u_{i+1}\times u_i)=0$。剩下的只有 $\nu_i u_i\times e_3$，没有第三坐标，所以 $\Delta S_3=0$。若 $\nu_i=\nu$，则 $\Delta S=h\nu(\sum_i u_i)\times e_3$；这里是球面中点之和，而非无条件等于用算术中点之和得到的式子。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 两分量向量场为 $\kappa u_1\times u_2,\ \kappa u_2\times u_1$，彼此相反，故 $|\delta_1|=|\delta_2|$ 且 $r_1=r_2=r>0$。两端总自旋都为 $r(u_1+u_2)$，若非零则方向相同。平行或反平行时叉积都为零，可以直接取两个端点等于原状态，近恒等分支的唯一性说明这些点是离散不动点。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 有 $r_1=\sqrt{1-h^2/4}=1-h^2/8+O(h^4)$，$r_3=\sqrt{1-4h^2/25}=1-2h^2/25+O(h^4)$，故 $r_1-r_3=-9h^2/200+O(h^4)$。能量差是 $-\tfrac9{250}h^3+O(h^5)$。真实一步能量差为零，二阶离散法允许 $O(h^3)$ 的一步局部误差；这项非零正好在允许的阶，不影响已证明的二阶收敛。

</div>

## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** Jacobian 的两个对角块为 $I$、$e^{-\gamma t}I$。每项 $dq_i\wedge dp_i$ 乘 $e^{-\gamma t}$，所以 $D_t^*\omega=e^{-\gamma t}\omega$；而体积因子是 $e^{-n\gamma t}$。在 $n=3$ 时，后者为 $e^{-3\gamma t}$，单个辛面积的比例仍为 $e^{-\gamma t}$。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** 拉回为 $e^{-\gamma_1t}dq_1\wedge dp_1+e^{-\gamma_2t}dq_2\wedge dp_2$，体积因子为 $e^{-(\gamma_1+\gamma_2)t}$。对非零 $t$，两个系数不同，所以没有统一的辛放缩因子；体积只记住它们的乘积。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 逆映射为 $D_{-h/2}\circ\Psi_h^{-1}\circ D_{-h/2}$。要与按步长 $-h$ 直接定义的 $S_{-h}$ 相同，必须有 $\Psi_{-h}=\Psi_h^{-1}$；只知道 $\Psi_h$ 可逆，不能自动把它的逆认成同一个方法的负步长。两边恰为同一个半步，倒序以后才保持同样排列。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 两个阻尼步各给 $e^{-\gamma h}$，故合计共形因子为 $e^{-2\gamma h}$、体积因子为 $e^{-2n\gamma h}$。更新在 $h=0$ 的导数会给 $X_H+2Y$，而非 $X_H+Y$；两者在一般非零动量上相差 $Y$。于是对原阻尼方程一般连一阶相容性都没有。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 逐项比较 $dq_i\wedge dp_j$，得 $\partial_jg_i=\lambda\delta_{ij}$。对任意 $j$ 选 $i\ne j$，混合偏导相等给 $\partial_j\lambda=\partial_j\partial_i g_i=\partial_i\partial_jg_i=0$，故 $\lambda$ 在连通区域上恒定。于是 $g(p)=\lambda p+b$。一维时没有 $i\ne j$ 可用，任意光滑且导数非零的 $g$ 都将 $dq\wedge dp$ 乘以局部因子 $g'(p)$，这个因子可以随 $p$ 变化。

</div>

<div data-mb-solution="ch31-ex06-answer" data-mb-for="ch31-ex06">

**31.6 解。** 三项偏导之和为 $z+z-2z=0$，且 $\beta(x,y)=1$。故 $H_1=xz^2/2-x$、$H_2=yz^2/2$，相应子场为 $(xz,0,1-z^2/2)$ 和 $(0,yz,-z^2/2)$，其和等于 $f$。省略第一子场的 $-x$ 后，纵向速度少了恒定的 $1$。两个子场仍分别是活跃平面上的 Hamilton 场，因此定理 31.2 的逐步行列式证明仍成立，但离散法一致逼近的是 $(xz,yz,-z^2)$。例如在原点，省略常量后的数值步停在原点，原方程却沿 $z$ 方向离开；需要用一致性来检测这个错误。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

**解 32.1。** 当 $\tau=1+d$，多项式是 $(z-1)(z-d)$，根为 $1,d$。当 $\tau=-(1+d)$，是 $(z+1)(z+d)$，根为 $-1,-d$。两种情形都有模长一的方向，所以不是所有非零初值都衰减到零；不等号不能放宽成小于等于。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

**解 32.2。** 此时 $\theta=\pi$、$A_{\mathrm{rot}}=-I$，故 $M=-\operatorname{diag}(1,d)$。纯位置初值只交替变号而不变模，两个阻尼半步都见到零动量。真实流的 $\dot H=-\gamma p^2$，虽初始 $p=0$，但 $q\ne0$ 时立刻有 $\dot p=-\omega^2q\ne0$，所以任意随后的正时间段都发生能量损失。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

**解 32.3。** $D A_{\mathrm V}D$ 送 $(0,1)$ 到 $(r,d/2)$，因为此时右上角为 $r$、右下角为 $d/2$。原能量在缩放坐标正比于范数平方，故比值为 $d+d^2/4=9/10+81/400=441/400>1$。但 $\theta=1$ 在稳定区内，谱稳定只要求重复多次最终衰减，并不限制原 Euclidean 范数每一步单调。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

**解 32.4。** 有 $\cosh\theta=1+\theta^2/2+\theta^4/24+O(\theta^6)$，所以
$$
\cosh\theta(1-\theta^2/2)=1-\frac5{24}\theta^4+O(\theta^6).
$$
这比一小而仍大于负一，因此是复根。由 $1-\cos\varphi=\varphi^2/2+O(\varphi^4)$，有 $\varphi=\sqrt{5/12}\,\theta^2+O(\theta^4)$，故 $\varphi/h=\sqrt{5/12}\,\omega^2h+O(h^3)$。真实临界系统无这个振荡。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

**解 32.5。** 令多项式为 $P(z)$，代入 $\tau=(1+d)(1-\theta^2/2)$，有 $P(-1)=1+\tau+d=(1+d)(2-\theta^2/2)<0$。$P(z)$ 在 $z\to-\infty$ 时正且趋于无穷，由连续性至少有一根在 $(-\infty,-1)$。行列式只规定两个根的乘积，一个根模长变得大于一，可以由另一个根额外缩小抵消。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

**解 33.1。** 将 $x+\gamma h d_h$ 代入 $I$，差值为 $\gamma h x^{\mathsf T}Cd_h+\gamma^2h^2d_h^{\mathsf T}Cd_h/2$。除去 $\gamma=0$ 的根，得到式 (33.1)。原步误差 $E_h=h x^{\mathsf T}Cd_h+h^2d_h^{\mathsf T}Cd_h/2$，整理出 $\gamma=1-2E_h/(h^2d_h^{\mathsf T}Cd_h)$，即 (33.2)。正定和非零斜率保证二次项严格非零；若矩阵不定，则可能有非零但二次型为零的方向，此分式不再可保证有效。靠近平衡时斜率也可能太小，不能无条件套其统一误差界。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

**解 33.2。** Euler 只有 $d_h=f(x)$，由连续守恒知 $x^{\mathsf T}Cd_h=0$。所以差值是 $\gamma^2h^2d_h^{\mathsf T}Cd_h/2$，除非 $\gamma=0$ 否则严格正；唯一的根就是原地不动。Euler 的通常阶数只有一，其 $E_h$ 为二阶量，与 (33.2) 的分母同阶，不能得到 $\gamma\to1$；前章给近一的保证明确要求至少二阶。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

**解 33.3。** 显式中点斜率为 $(A+hA^2/2)x$，用 $A^2=-\omega^2I$ 与斜对称性得 $\gamma=1/(1+\omega^2h^2/4)$。于是松弛矩阵为
$$
\frac{(1-\omega^2h^2/4)I+hA}{1+\omega^2h^2/4}.
$$
另一方面 $(I-hA/2)^{-1}=(I+hA/2)/(1+\omega^2h^2/4)$，所以乘上 $(I+hA/2)$ 后正是上式。在 $\omega h=2$ 时，松弛矩阵为 $A/\omega$，它正是按场的旋转方向转过 $\pi/2$ 的正交矩阵；而真旋转的名义时刻角度为二弧度。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

**解 33.4。** 代入所给斜率及松弛根，得
$$
(Q,P)=\left(\frac{h}{1+h^2/4},\frac{1-h^2/4}{1+h^2/4}\right).
$$
分子平方和恰为 $(1+h^2/4)^2$，故仍在单位圆上。真实第一坐标满足 $q'(0)=1$、$q''(0)=q'(0)p(0)+(1+q(0))p'(0)=1$，所以 $q(h)=h+h^2/2+O(h^3)$，而 $Q=h+O(h^3)$。差为 $-h^2/2+O(h^3)$，二次系数非零，显示固定名义时刻的一步误差确实可能降阶。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

**解 33.5。** 令 $F(t)=\Phi_t(x)$。将原终点误差乘 $\gamma$ 后剩下
$$
(\gamma-1)\int_0^h F'(u)du-\int_h^{\gamma h}F'(s)ds .
$$
若 $\gamma=1$，直接消失；否则把两项除以各自的带符号长度，得到的两个平均导数之差至多为 $O(h)$，因为它们采样的时刻全部在一个长度 $O(h)$ 的区间且 $F'$ 为 Lipschitz。乘回带符号长度 $(\gamma-1)h$，即得 $O(|\gamma-1|h^2)=O(h^{p+1})$。再加 $\gamma O(h^{p+1})$，得到实际时刻的总局部误差 $O(h^{p+1})$。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 由于 $G_h(1)=O(h^{p+1})=O(h^3)$，Taylor 展开 $G_h(1)=h\nabla I(x)\cdot d_h+h^2c_h/2+O(h^3)$ 给 $h\nabla I(x)\cdot d_h=-h^2c_h/2+O(h^3)$。再展开 $h\nabla I(x+\gamma h d_h)\cdot d_h$ 即得 (34.1)。若 $c_h\ge c_0>0$ 且该展开余项绝对值至多 $C_0h^3$，则在 $3/4\le\gamma\le5/4$ 上，主项至少 $c_0h^2/4$；取 $C_0h\le c_0/8$，便有 $G_h'\ge c_0h^2/8$，给出明确的严格单调区间。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 有 $e^{q_h}=1+h-h^3/3+O(h^4)$，$p_h=1-h-h^2/2-h^3/8+O(h^4)$，故 $p_h^2/2=1/2-h+3h^3/8+O(h^4)$。加起来比 $3/2$ 多 $h^3/24+O(h^4)$。因 $c_h=2+O(h)$ 且已知根 $\gamma_h=1+O(h)$，在它与一之间 (34.1) 给 $G_h'=h^2(1+O(h))$。由均值定理，
$$
\gamma_h-1=-\frac{h^3/24+O(h^4)}{h^2(1+O(h))}=-h/24+O(h^2).
$$

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** 严格单调意味着在该区间 $\varphi$ 单射，于是 $\varphi(I(x+\gamma h d_h))=\varphi(I(x))$ 当且仅当 $I(x+\gamma h d_h)=I(x)$，根集合相同，无论新方程是否还能显式解。若 $I=\|x\|^2/2$，其指数函数严格递增，且 $\nabla^2 e^I=e^I(I_d+xx^{\mathsf T})$ 正定（$I_d$ 为单位矩阵），满足本章的凸性条件，松弛系数仍是上一章同一分式。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** 两频率和名义步长代入上一章的显式根，分别得 $\gamma_1=1/(1+1/4)=4/5$、$\gamma_2=1/(1+4/4)=1/2$。两初始分量非零，所用非平凡根确实唯一，各自要求标量取不同值，故不存在一份共同非零根同时保两份范数。唯一共同的代数根零只意味着完全不前进；即使调整总范数，也不能由其守恒推出两个分量各自守恒。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 从初误差零递推，得
$$
e_k\le Ch^{p+1}\sum_{j=0}^{k-1}e^{L(t_k-t_{j+1})}
\le Ch^{p+1} k e^{LT}.
$$
因实际每步至少 $h/2$，$t_k\le T$ 推出 $k\le2T/h$，故 $e_k\le2CTe^{LT}h^p$。此递推每次用的是精确流经过同一次实际时间增量 $\gamma_j h$ 的误差；若换成名义增量，则还要比较两个不同长度的真流，从而引入时间偏移的额外误差。本式不能在名义网格上不加处理地套用。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 以 $(q,p)$ 分块直接求得 $A^\#=\operatorname{diag}(V^{\mathsf T},U^{\mathsf T})$，所以 $B=\operatorname{diag}(V^{\mathsf T}U,U^{\mathsf T}V)$。若两阵为正对角阵，记元素 $u_i,v_i>0$，则 $B$ 对应每对元素都为 $u_iv_i$。经校正，$q_i$ 方向乘数为 $\sqrt{u_i/v_i}$，$p_i$ 为 $\sqrt{v_i/u_i}$；它们相乘为一，因而保住每对坐标的交替形式。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 只需将 $C_1^2=(I-D/2)^2$ 与 $I+D$ 相乘，得到 $I-3D^2/4+D^3/4$，所以与能否对角化无关。当 $C_2=I-D/2+3D^2/8$ 时同样计算，得到

$$
C_2(I+D)C_2-I
=\frac58D^3-\frac{15}{64}D^4+\frac9{64}D^5.
$$

只要 $D^\#=D$，两端的修正都是这个同一多项式，故没有交换次序的额外项。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** $B=A^\#A=(1+\epsilon)^2I$，在足够小的 $\epsilon$ 下正分支给 $B^{-1/2}=(1+\epsilon)^{-1}I$，所以 $\mathcal P(A)=S$。逆矩阵为 $(1+\epsilon)^{-1}S^{-1}$，相应的平方根校正是乘 $1+\epsilon$，因此 $\mathcal P(A^{-1})=S^{-1}=\mathcal P(A)^{-1}$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** 旋转块乘积的转角沿同一个旋转方向相加。迭代 $N$ 步的转角为 $N\arctan h$，而精确角为 $Nh=T$。由 $\arctan h=h-h^3/3+O(h^5)$，取未按 $2\pi$ 重新折叠的角，得误差

$$
N(\arctan h-h)=-Th^2/3+O(Th^4).
$$

固定 $T$ 下它为二阶，而单步相位误差为三阶。二者分别对应全局与局部误差；状态误差也至多是两角差乘初始半径。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 在按坐标对成组的基底中 $J=\operatorname{diag}(J_2,J_2)$，$B$ 是两个标量块 $(1+h^2\omega_j^2)I_2$。所以

$$
\mathcal P(A)=\operatorname{diag}\left(
\frac{I_2+h\omega_1J_2}{\sqrt{1+h^2\omega_1^2}},
\frac{I_2+h\omega_2J_2}{\sqrt{1+h^2\omega_2^2}}
\right).
$$

一个共同因子 $c$ 要保每个独立辛平面就必须满足 $c^2(1+h^2\omega_1^2)=c^2(1+h^2\omega_2^2)=1$；当 $h\ne0$ 且频率绝对值不同时无解。使用全局行列式因子可以保四维体积，却不保每个平面的辛形式。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**解 36.1。** 将 $x=(q,p)$ 插到第一变量，得 $\delta_{sx}(x,v)=g(sq,sp)(qv_p-pv_q)$，故

$$
\alpha=\left[\int_0^1 s g(sq,sp)\,ds\right](q\,dp-p\,dq).
$$

若 $g$ 齐次次数 $m$，积分为 $g(q,p)/(m+2)$。用乘积法则求导，外微分等于 $[q\partial_qg+p\partial_pg+2g]dq\wedge dp/(m+2)=g\,dq\wedge dp$，此处用了齐次 Euler 恒等式。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**解 36.2。** 逐点投影为 $M=\operatorname{diag}(\sqrt{f'},1/\sqrt{f'})$。第一行可积分为 $q$ 的函数，第二行若为导数必须满足 $\partial_q M_{22}=\partial_p M_{21}=0$，即 $f''=0$。所以在任何连通小矩形上，点态修正可积的充要条件是 $f'$ 为常数；此时积分给线性加平移的辛映射。实际映射的另一份修正为 $\Psi(q,p)=(q,p/f'(q))$，使 $(F\circ\Psi)(q,p)=(f(q),p/f'(q))$；它的 Jacobian 是下三角阵且行列式一，在 $f'>0$ 的光滑局部定义域内严格保辛，不需要 $f'$ 恒定。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**解 36.3。** 速度上界为 $\eta/(1-\eta)$；要它严格小于 $R-r=1$，取 $0\le\eta<1/2$ 即可。若 $\eta=1/4$，时间一内最大位移估计为 $(1/4)/(3/4)=1/3$。所以从半径一的球出发的轨线不会到达半径二的边界，可用光滑向量场在内部紧子球上的 ODE 延拓保证所需的时间区间。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**解 36.4。** 当 $q_0=0$ 时 $\rho^2=1$，正分支恒为一；当 $t=0$ 时也得到 $\rho(0)=1$。在 $\epsilon$ 近零处设 $\rho=1+\epsilon a+O(\epsilon^2)$，代入隐式式，得 $2a+2tq_0/3=0$。所以 $\Psi_1(q,p)=(q-\epsilon q^2/3,\ p-\epsilon qp/3)+O(\epsilon^2)$，合成 $F$ 则为

$$
\widehat F(q,p)=\big(q-\epsilon q^2/3,\ p+2\epsilon qp/3\big)+O(\epsilon^2).
$$

在有界内部域上，隐式函数关于 $(q,p,\epsilon)$ 光滑，展开也成立于 $C^1$。首阶位移场的散度等于 $-2q/3+2q/3=0$，所以面积乘子为 $1+O(\epsilon^2)$。这是对精确保辛定理的一阶检验，不是对高阶保辛的替代证明。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**解 36.5。** 对 $F_h$ 和 $G_h$ 分别应用 36.3 的一步估计，可得 $\|\widehat F_h-\Phi_h\|=O(h^{p+1})$ 与 $\|\widehat G_h-\Phi_h\|=O(h^{p+1})$。由三角不等式，二者之差也是 $O(h^{p+1})$，但这只比较同一个输入点的一步。即便每步都保辛，不同步之间的相位误差也会累积；非线性流还有可能放大初始偏差，并且轨道可能离开共同校正域。没有进一步的稳定性与共同存在域假设，就不能将一步误差界解读为长时轨道相同。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**解 37.1。** (37.4) 给 $\hat a=1-\theta$，而两表相同要求 $\theta=1-\theta$，即 $1/2$，正是隐式中点。当 $\theta=0$ 时 $Q=q,P=p-hH_q(q,P)$，故先隐式动量更新、再位置更新，为辛 Euler 的动量先行版本；当 $\theta=1$ 时 $P=p,Q=q+hH_p(Q,p)$，然后动量更新，为另一版本。在可分情况下，两者分别化为先踢后漂、先漂后踢。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**解 37.2。** $dK_i=T_{pp}(P_i)dP_i$、$dL_i=-V_{qq}(Q_i)dQ_i$，其 Hessian 对称，所以每个同类楔积和是零（交换两个分量使楔积变负，系数却相同）。此时只要 $b_i\hat a_{ij}+\hat b_j a_{ji}=b_i\hat b_j$ 对所有指标成立，(37.2) 的全部项都消失，即为辛步，不需要另有逐项相等的 $b_i=\hat b_i$。不可分时 $dK_i$ 与 $dL_i$ 各含混合的 $dQ_i,dP_i$ 分量，只有它们按相等系数相加时混合项一般才能取消。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**解 37.3。** 由于权重相等，(37.4) 即 $\hat a_{ij}=1/2-a_{ji}$，所以
$$
\widehat A=\begin{pmatrix}1/2&-1/2\\1/2&1/2\end{pmatrix}.
$$
两份行和值分别为 $c=(0,1)^{\mathsf T}$、$\hat c=(0,1)^{\mathsf T}$，后者虽行和值相等，矩阵本身却不相同。二者与 $b$ 点积均为 $1/2$，权重和为一，故 (37.7) 给二阶精度；由构造满足 (37.3)，还精确保辛。配对表中存在上三角非零系数，因此分区方法一般隐式。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**解 37.4。** $H_p=q^2,H_q=2qp$，代入阶段方程即 $Q=q,P=p-2hqP$，所以 $p_+=p/(1+2hq)$，$q_+=q+hq^2$。其 Jacobian 为
$$
\begin{pmatrix}
1+2hq&0\\ -2hp/(1+2hq)^2&(1+2hq)^{-1}
\end{pmatrix}.
$$
行列式为一，和充分条件的辛性相符。若 $1+2hq=0$，不能再使用这一局部解析分支，故须有题中的非零条件。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**解 37.5。** 前向 (37.6) 的最后一式可改写为 $P=p_++hH_q(q_+,P)/2$，恰是从新点以 $-h$ 求第一阶段；前向第二式改写成 $q=q_+-h[H_p(q_+,P)+H_p(q,P)]/2$，恰是逆步第二式；前向第一式则改写为逆步最后一式 $p=P+hH_q(q,P)/2$。这些等式说明在唯一局部分支内反步还原。对两表，$c=(0,1)^{\mathsf T},\hat c=(1/2,1/2)^{\mathsf T}$，故 $b^{\mathsf T}c=b^{\mathsf T}\hat c=1/2$，又权重之和为一，给局部误差 $O(h^3)$，全程没有假设 $H$ 可分。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**解 38.1。** 单阶段 $a=0,b=1$，$Q=q,J=Df(q)$，故 $v=h p_+$，$p=p_++hJ^{\mathsf T}p_+=(I+hJ)^{\mathsf T}p_+$。直接微分 $\Phi_h(q)=q+hf(q)$ 给同样结论。这条逆向传播即使 $I+hJ$ 奇异也定义良好。若其可逆，前向协向量为 $p_+=(I+hJ)^{-\mathsf T}p$，绝不是普通 Euler 公式 $p_+=(I-hJ^{\mathsf T})p$。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**解 38.2。** 两阶段为 $Q_1=q,Q_2=q+hq^2/2$，$J_1=2q,J_2=2Q_2$。逆向先有 $v_2=hp_+$，再有 $v_1=hJ_2v_2/2=h^2Q_2p_+$。故
$$
p=p_+(1+2hQ_2+2h^2qQ_2).
$$
直接求导 $q_+=q+h(q+hq^2/2)^2$ 得 $\Phi_h'(q)=1+2hQ_2(1+hq)$，两式完全相同。第一阶段虽然没有直接输出权重，却进入 $Q_2$，删去 $v_1$ 会漏掉 $2h^2qQ_2$ 的链式导数项。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**解 38.3。** 原步的稳定因子为 $R(z)=1+z+z^2/2$，故 $p=R(z)p_+$，即 $p_+=R(z)^{-1}p$ 当 $R(z)\ne0$。普通 Heun 同时用于连续伴随给 $p_+=R(-z)p$，所以面积乘子 $(1+z+z^2/2)(1-z+z^2/2)=1+z^4/4$。常步长重复 $N$ 步则总乘子为 $(1+z^4/4)^N$。正确离散协切提升每步乘子恰为一，无此误差。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**解 38.4。** 正向切向量 $\delta q_3=M_2M_1M_0\delta q_0$，反向梯度 $p_0=M_0^{\mathsf T}M_1^{\mathsf T}M_2^{\mathsf T}p_3$。一步中由 $p_i=M_i^{\mathsf T}p_{i+1}$、$\delta q_{i+1}=M_i\delta q_i$ 有 $p_i^{\mathsf T}\delta q_i=p_{i+1}^{\mathsf T}\delta q_{i+1}$，逐步得到全链相等。这只用相邻矩阵与其转置的关系，绝不交换矩阵。若每个 $M_i$ 可逆，还可以用 $p_{i+1}=M_i^{-\mathsf T}p_i$ 解释为正向的协切提升。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**解 38.5。** 微分端点式得 $(I-hJ/2)\delta q_+=(I+hJ/2)\delta q$，故 $D\Phi_h=(I-hJ/2)^{-1}(I+hJ/2)$（小步长时两个矩阵可逆）。单阶段 $a=1/2,b=1$ 的辛共轭仍是 $1/2$，所以协向量也满足 $p_+=p-(h/2)J^{\mathsf T}(p+p_+)$，即
$$
p_+=(I+hJ^{\mathsf T}/2)^{-1}(I-hJ^{\mathsf T}/2)p
=D\Phi_h^{-\mathsf T}p.
$$
最后一个等式由逆与转置的乘积次序直接核对。隐式中点在这里确实可用同一张表，其理由是表本身满足辛自共轭，而不是因为任何 Runge–Kutta 步都能这样做。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**解 39.1。** 一次首一正交多项式为 $t-1/2$，故 $c_1=1/2$，$\ell_1=1$，从 (39.1) 得 $b_1=1,a_{11}=1/2$。阶段 $Y=y_0+(h/2)f(Y)$、终点 $y_1=y_0+h f(Y)$，所以 $Y=(y_0+y_1)/2$，即隐式中点公式。交换 $y_0,y_1$ 并令 $h$ 变成 $-h$，方程保持不变，且小步长选定分支唯一，故时间对称。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**解 39.2。** $\ell_i^2$ 的次数不超过 $2s-2$，故其 Gauss 求积积分精确；在全部节点仅第 $i$ 个取一，所以 $\int_0^1\ell_i^2=b_i>0$。由 (39.4) 取 $i=j$ 得 $2b_i a_{ii}=b_i^2$，可除正数 $b_i$ 得 $a_{ii}=b_i/2$。最后 $\sum_j\ell_j(t)=1$（在所有节点相等且次数至多 $s-1$），从零积分到 $c_i$ 便得 $\sum_j a_{ij}=c_i$。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**解 39.3。** 记 $A_*=\max_i\sum_j|a_{ij}|$、$M_*=\max_j\|Y_j-y_0\|$、Lipschitz 常数 $L$。阶段方程给 $M_*\le |h|A_*(\|f(y_0)\|+LM_*)$。取 $|h|A_*L<1$，则 $M_*\le |h|A_*\|f(y_0)\|/(1-|h|A_*L)$。若某个 $Y_i=y_0$，因 $h\ne0$ 及行和 $c_i$，有 $c_i f(y_0)=-\sum_j a_{ij}(f(Y_j)-f(y_0))$，从而 $c_i\|f(y_0)\|\le A_*LM_*\le |h|A_*^2L\|f(y_0)\|/(1-|h|A_*L)$。取步长进一步小到最后系数小于 $\min_i c_i>0$，即迫使 $f(y_0)=0$。再由 $M_*$ 上界得所有 $Y_j=y_0$，终点也为 $y_0$。不应将这条小步长结论扩展到任意步长或任意系数表；它用到了 Gauss 节点的严格正性。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**解 39.4。** 对 $\varphi_{h-t}(u_h(t))$ 求导得 $-f(\varphi_{h-t}(u_h))+D\varphi_{h-t}(u_h)u_h'$。利用自治流半群性质，对初始点沿 $f$ 的微小时间变化求导，得 $D\varphi_\sigma f=f\circ\varphi_\sigma$。于是上式等于 $D\varphi_{h-t}(u_h)(u_h'-f(u_h))$，积分即 (39.7)。若节点残差范数不超过 $\delta$，在短时间流微分有界为 $M$ 时，$\|G_h(hc_i)\|\le M\delta$；权正且和为一，求积和范数不超过 $hM\delta$。若其余导数界仍成立，求积误差为 $O(h^{2s+1})$，故端点误差界为 $O(h^{2s+1})+hM\delta$。这里估计的是实际给定数值曲线的残差效果，不声称任何有限阶段迭代都自动有同样导数界。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**解 39.5。** 设 $V=y_0+h V_1(\tau)+h^2 V_2(\tau)+h^3 V_3(\tau)+O(h^4)$，由正文归纳 $\deg V_j\le j$。二次 $\tau$ 导数使常数和一次项消失，所以 $\partial_\tau^2 V=O(h^2)$；三次导数还使二次项消失，所以 $\partial_\tau^3V=O(h^3)$。对物理时间求导需要乘相应的 $h^{-j}$，故两阶物理导数均一致 $O(1)$。仅知每个 $V$ 的 $\tau$ 次数三，只能保证四阶及更高导数为零，二三阶的系数可能不随 $h$ 缩小，因此不能纯靠次数推出物理时间导数界。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**解 40.1。** 代入系数公式得 $P_1=1+z/2$，$P_2=1+z/2+z^2/12$，$P_3=1+z/2+z^2/10+z^3/120$。由 $C_s=(s!)^2/((2s)!(2s+1)!)$，依次 $C_1=1/12,C_2=1/720,C_3=1/100800$。对应角度误差首项是 $-\vartheta^3/12$、$-\vartheta^5/720$、$-\vartheta^7/100800$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**解 40.2。** $R_1(-10)=(1-5)/(1+5)=-2/3$，模长为 $2/3$，而实际乘子 $e^{-10}$ 约为 $4.54\cdot10^{-5}$。数值没有增长所以稳定，但保留的模态振幅远大于精确流，并带有符号反转。A 稳定性只规定左半平面模长不超过一；若还要求刚性极限 $z\to-\infty$ 时稳定函数趋零，则是 L 稳定条件，中点法不满足后者。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**解 40.3。** $U$ 非零且 $U(0)=0$，故 $U(t)/t$ 是次数至多 $s-1$ 的多项式。对实 $t$，$\operatorname{Re}(U'\overline U)=\frac12(|U|^2)'$。分部积分给 $\operatorname{Re}\int_0^1 U'\overline U/t=|U(1)|^2/2+\frac12\int_0^1|U|^2/t^2$，零点边界项因 $U=O(t)$ 而零，积分因 $U$ 不恒零严格正。$U'(t)$ 和 $\overline{U(t)/t}$ 分别为次数不超过 $s-1$ 的多项式（后者对实 $t$ 只共轭系数），乘积次数不超过 $2s-2$，实虚两部分都能精确求积。若节点满足齐次阶段关系且 $\operatorname{Re}z\le0$，求积反而给非正，矛盾。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**解 40.4。** $R_2(iy)=(1-y^2/12+iy/2)/(1-y^2/12-iy/2)$，非零分子分母互为共轭，故模长一。在 $y=0$ 附近其连续角度为 $2\arctan(\frac{y}{2(1-y^2/12)})$。令 $u=y/2+y^3/24+y^5/288+O(y^7)$，利用 $\arctan u=u-u^3/3+u^5/5+O(u^7)$ 得二倍展开为 $y-y^5/720+O(y^7)$。对应首个相位滞后系数精确 $1/720$，与一般公式相符。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**解 40.5。** 三阶段 $C_3=1/100800$，故固定时间 $T$、小步长 $h$ 时累计相位误差为 $-T\omega^7h^6/100800+O(T|\omega|^9h^8)$。把步长缩小一半而保持 $T$，主项绝对值乘 $2^{-6}=1/64$，即约缩小六十四倍。在此计算中振幅仍在每次精确 Gauss 步中保持，因为 $\omega h$ 对应纯虚轴稳定函数的模长一。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**解 41.1。** $P_0=1$，$V(\tau)=y_0+h\tau\gamma_0=y_0+\tau(y_1-y_0)$。端点方程为 $y_1-y_0=h\sum_i b_i f(y_0+c_i(y_1-y_0))$。$k=1$ 的 Gauss 节点是 $1/2$、权一，退化为隐式中点。$k=2$ 时 $2k=4\ge 3s=3$，对三次 Hamilton 函数精确守能；这里甚至四次也在次数界内。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**解 41.2。** 次数条件 $6\cdot3=18\le2k$，最少取 $k=9$ 才由统一充分条件保证。全局解阶数一般为 $2s=6$，能量偏差在精确阶段解下恒为零。若只取三个节点，则 $2k=6<18$，不能由该条件保证一般六次 Hamilton 函数守能；个别函数可能巧合地守能，故也不能据此断言每个都会改变能量。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**解 41.3。** 任取一条次数至多 $s$ 的候选曲线，$f(V(\tau))=LV(\tau)+d$ 次数也至多 $s$，与 $P_\ell(\tau)$ 相乘的每个分量次数至多 $s+\ell\le2s-1$。$k\ge s$ 的 Gauss 求积全部精确，所以各正交矩恰等于 $\int_0^1P_\ell(\tau)f(V(\tau))d\tau$，与 $k$ 无关。故所定义的隐式方程也与 $k$ 无关，近邻唯一分支当然给同一解。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**解 41.4。** 两基为一和 $\sqrt3(2\tau-1)$，所以约束可写为 $\sum_ib_i r_h(hc_i)=0$ 以及 $\sum_i b_i c_i r_h(hc_i)=0$（等价于原正交基）。一次 Taylor 多项式 $F_h(0)+tF_h'(0)$ 的加权残差和为零，由此余项 $O(h^2)$ 和残差 $O(h^2)$ 相乘，再乘步长，贡献 $O(h^5)$；四节点求积自身的误差为 $O(h^9)$，因此总端点误差为 $O(h^5)$，并非 $O(h^9)$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**解 41.5。** 曲线仍为次数至多 $s$，满足次数界时 Gauss 求积精确给真实能量变化，
$$
H(y_1)-H(y_0)=h\sum_\ell \eta_\ell^T\gamma_\ell
=h\sum_\ell\eta_\ell^T(J\eta_\ell+e_\ell)
=h\sum_\ell\eta_\ell^Te_\ell.
$$
由于反对称项为零，上界是 $\lvert h\rvert(\sum_\ell\|\eta_\ell\|^2)^{1/2}(\sum_\ell\|e_\ell\|^2)^{1/2}$。在共同紧域内梯度有界、固定求积表使前一因子有统一上界。因此即使求积节点够多，非线性阶段误差仍可能造成非零能量缺失。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**解 42.1。** $P_0=1,I_0(t)=t$，故 $a_{ij}=c_i b_j$，$A=cb^T$。$G_1=\sum_i b_i c_i=\int_0^1t\,dt=1/2$，因一次求积已精确，任意 $k\ge1$ 都取同一值。稳定函数为 $1+z/(1-z/2)=(1+z/2)/(1-z/2)$，与中点一致。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**解 42.2。** 由 (42.5)，列零对应 $P_0/2+\xi_1P_1$，列一对应 $\xi_2P_2-\xi_1P_0$；投影掉 $P_2$，故
$$
G_2=\begin{pmatrix}1/2&-\xi_1\\\xi_1&0\end{pmatrix},
\qquad \xi_1=\frac1{2\sqrt3}.
$$
$I_2-zG_2$ 的行列式为 $1-z/2+z^2\xi_1^2=1-z/2+z^2/12$，其逆矩阵左上元为该行列式的倒数。代入 (42.4) 得 $(1+z/2+z^2/12)/(1-z/2+z^2/12)$。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**解 42.3。** 对列向量 $v$，由 (42.6) 的二次型为 $2\xi_s (p_s^TBv)(p_{s-1}^TBv)$。这两个线性泛函独立（因 $B$ 可逆、两向量独立），故可分别选 $v$ 使读数为 $(1,1)$ 或 $(1,-1)$，从而二次型既取正也取负。秩正好二已证，于是非零特征值中恰一正一负。这里不必求两个具体特征值。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**解 42.4。** 当 $q_0=0,p_0=1$，第二式给 $p_1=1-hq_1^2/3$，第一式化为 $q_1=h-h^2q_1^2/6$。小步长分支 $q_1=h+O(h^4)$，重新代入得 $q_1=h-h^4/6+O(h^7)$。式 (42.8) 变为 $(1+h^2q_1/6)/(1+h^2q_1/3)$，展开给 $1-h^3/6+O(h^6)$。因此一般不保辛，尽管能量仍精确守恒；二阶解精度只要求每步状态和精确一步相差 $O(h^3)$，不要求导数行列式精确为一，也不与此缺失项矛盾。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**解 42.5。** $k=s=2$ 是两节点 Gauss，辛系数条件成立，四次 Hamilton 函数在 $4s=8>2k=4$ 时不满足统一守能次数界，故不保证精确守能而非断言必不守能。$s=2,k=4$ 有 $4s=8=2k$，精确守能；但因 $k>s$，辛系数缺失矩阵秩二，所以该表不满足一般保辛条件。两者全局一般阶数都为四，线性稳定函数都由练习 42.2 给出的二阶分子分母有理式决定。较多节点在这里提高的是线积分精确次数，不是一般解的阶数。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1 解。** 若 $X^T=-X,Y^T=-Y$，则 $[X,Y]^T=Y^TX^T-X^TY^T=YX-XY=-[X,Y]$。反对称性对实线性组合封闭。对任意反对称 $Z$，$(e^Z)^Te^Z=e^{-Z}e^Z=I$，故正交。由 $\det(e^Z)=e^{\operatorname{tr}Z}=1$（反对称的对角元全零），还得到行列式为一。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2 解。** 内层积分为 $\int_{-h/2}^x(y-x)\,dy=-\tfrac12(x+h/2)^2$，再积分乘 $\frac12$ 即 $-h^3/12$。原传播迭代只出现 $A(c+x)A(c+y)$ 且 $y<x$；全正方形中的逆序部分变为 $A(c+y)A(c+x)$，二者相减才是交换子。不同时刻的矩阵一般不交换，所以不能将逆序部分当作相同矩阵积。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3 解。** 所有 $A(t)$ 是 $D$ 的标量倍数，故传播为
$\exp((\int_{-h/2}^{h/2}(1+t^2)dt)D)=\exp((h+h^3/12)D)$。
$A_0=D,A_1=0,A_2=2D$，因此中点指数 $M_h=e^{hD}$ 缺少 $h^3D/12$；三阶截断 $C_h=\exp((h+h^3/12)D)$ 在该例恰好精确。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4 解。** $\int t e^{-t}dt=-(t+1)e^{-t}$，故

$$
 e^{h/2}\int_{-h/2}^{h/2}t e^{-t}dt
 =(1-h/2)e^h-(1+h/2).
$$

展开 $e^h$ 得 $-h^3/12-h^4/24+O(h^5)$。它不是 $h$ 的奇函数（四次项非零）；中心化反演只说明传播矩阵 $U_{-h}=U_h^{-1}$，局部矩阵对数才是奇函数。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5 解。** 令 $N$ 为总步数。精确望远镜差式为

$$
 S_N\cdots S_1-U_N\cdots U_1
 =\sum_{j=1}^N S_N\cdots S_{j+1}(S_j-U_j)U_{j-1}\cdots U_1,
$$

空乘积为恒等。每项范数至多 $e^{K(N-1)h}Ch^{p+1}$，故总范数至多 $C(Nh)e^{KNh}h^p$。固定 $Nh=t_f-t_0$ 后成为常数倍 $h^p$，得证。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1 解。** $\delta^2=1/12$，取正根 $\delta=\sqrt3/6$；再由 $\delta(\beta-\alpha)=1/6$ 得 $\beta-\alpha=1/\sqrt3$。结合和为 $1/2$，$\alpha=1/4-\sqrt3/6=(3-2\sqrt3)/12<0$，$\beta=1/4+\sqrt3/6=(3+2\sqrt3)/12>0$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2 解。** 两指数都是 $D$ 的标量倍数，故乘积为 $\exp(B_1+B_2)=\exp(h(A_-+A_+)/2)$。采样点为 $\pm\delta h$，平均后二奇次项消失，剩 $2+\delta^2h^2=2+h^2/12$。所以 $S_h=\exp((2h+h^3/12)D)$。直接积分 $2+t+t^2+t^3$ 跨对称区间也得到 $2h+h^3/12$，故传播完全相同。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3 解。** 写 $r=e^{h/2}$，由 (44.6) 得 $e^{B_1}=\begin{pmatrix}r&-h(r-1)/3\\0&1\end{pmatrix}$，$e^{B_2}=\begin{pmatrix}r&h(r-1)/3\\0&1\end{pmatrix}$。错误顺序的非对角元是 $h(r-1)^2/3=h^3/12+O(h^4)$。精确传播的非对角元为 $-h^3/12+O(h^4)$，故数值减精确的首项是 $+h^3/6$，正与 $[D,N]=N$ 的 (44.5) 对应。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4 解。** 对 $X=\begin{pmatrix}x&y\\z&w\end{pmatrix}$ 直接乘得 $X^TB+BX=(x+w)B$，故当且仅当迹零。所给 $A(t)$ 处处迹零，两个指数矩阵的线性组合也迹零，指数的积保 $B$。中心零时 $A_0=N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，$A_1=\operatorname{diag}(1,-1)$，$A_2=0$；由于 $A_0A_1=-N,\ A_1A_0=N$，有 $[A_0,A_1]=-2N$，故目标三阶项为 $-h^3[A_0,A_1]/12=h^3N/6$。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5 解。** 数值非对角元减精确元的五阶系数是

$$
 -\frac7{576}+\frac1{80}=\frac1{2880}.
$$

因此误差为 $h^5/2880+O(h^6)$。反演性意味着局部传播的对数只有奇数阶 Taylor 系数，特别会消去四阶误差，却不迫使下一项五阶消失。传播矩阵本身甚至可以有偶次项，所以反演性绝不等同于精确传播。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1 解。** 若 $[U,V]=0$，则对所有 $j\ge1$ 有 $\operatorname{ad}_U^jV=0$，故 (45.3) 只剩 $V$。若时间生成矩阵两两交换，取 $U(t)=\int_{t_0}^t A(s)\,ds$，则 $[U(t),A(t)]=0$，所以由 (45.5) 直接有 $U'=A(t)$。因此精确演化矩阵为 $\exp(\int A)$，不需非交换的 Magnus 修正。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2 解。** 一次系数 $1/2-1/2=0$；二次系数 $1/6-1/4+1/12=0$；三次系数 $1/24-1/12+1/24=0$。常数为一，所以乘积为 $1+O(z^4)$，核对逆级数中常、一次、二次项以及三次系数为零。由于这是单一算子 $\operatorname{ad}_U$ 的幂级数，乘法次序不产生额外交叉问题。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3 解。** $K_1=X$。在 $K_2$ 中 $U=hX/2$，与 $X$ 交换，故两个显式交换子为零，$K_2=X$；相同地 $K_3,K_4$ 都等于 $X$。因此 $U_h=h(X+2X+2X+X)/6=hX$，群更新为 $e^{hX}Y_0$，正是常系数矩阵方程的精确解。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4 解。** 由向量三重积恒等式，$[J_a,J_b]v=a\times(b\times v)-b\times(a\times v)=(a\times b)\times v$，所以 $[X,Z]=J_{e_3}$，再与 $X$ 交换得到 $[X,[X,Z]]=J_{e_1\times e_3}=-J_{e_2}=-Z$。根据 (45.8)，完整坐标减一次截断坐标的误差为 $-h^4Z/96+O(h^5)$，非零首项说明一次截断一般不是四阶方法。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5 解。** 代数条件 $U^{\mathsf T}\mathsf J+\mathsf J U=0$ 对线性组合及交换子封闭，因此 (45.7) 的所有代数阶段及加权和满足该条件。对任一此类 $U$，函数 $s\mapsto(e^{sU})^{\mathsf T}\mathsf J e^{sU}$ 的导数为零，初值为 $\mathsf J$，所以每个指数都保持 $\mathsf J$；与现有群状态乘法仍保持。此过程不需要对不同阶段群元素做可能破坏约束的普通平均。但它只证明了指定的群结构，不产生任意额外非线性能量的守恒定理。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1 解。** 若 $Y=\mathcal C(U)$，则 $(I-U/2)Y=I+U/2$，整理得 $Y-I=(U/2)(Y+I)$，右乘 $(Y+I)^{-1}$ 即得逆式。反过来对靠近恒等的 $Y$ 代回验证成立。若 $Y^\dagger=Y^{-1}$，则 $U^\dagger=2(Y^{-1}+I)^{-1}(Y^{-1}-I)$；两个矩阵是 $Y$ 的函数可交换，利用 $Y^{-1}+I=Y^{-1}(Y+I)$、$Y^{-1}-I=Y^{-1}(I-Y)$ 得 $U^\dagger=-2(Y+I)^{-1}(Y-I)=-U$。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2 解。** 伴随运算次序反转，且 $U^\dagger=-U,A^\dagger=-A$。因此

$$
((I-U/2)A(I+U/2))^\dagger
=(I-U/2)(-A)(I+U/2)
=-(I-U/2)A(I+U/2).
$$

故它仍满足反伴随条件，在 Lie 代数中。这个结论不要求 $U$ 与 $A$ 交换。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3 解。** $hK_1=X$，第二阶段坐标为 $X/2$，所以 $hK_2=X(1-X^2/16)=X-X^3/16$。第三阶段坐标为 $(X-X^3/16)/2$，故

$$
hK_3=X\bigl(1-(X-X^3/16)^2/16\bigr)
=X-X^3/16+X^5/128+O(X^7).
$$

于是第四阶段用 $U=hK_3$，得 $hK_4=X-X^3/4+X^5/32+O(X^7)$。加权和除六后五次系数为 $(2/128+1/32)/6=1/128$，三次系数为 $(-2/16-2/16-1/4)/6=-1/12$，即 (46.7)。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4 解。** 总角误差为 $-T\omega^5h^4/1920+O(h^6)=-32h^4/1920+O(h^6)=-h^4/60+O(h^6)$。每个步都是 $SO(2)$ 元素，故乘积也是正交旋转，对任意初始二维向量 $v$ 保持 $\|v\|$ 精确。转角偏差改变方向，而不会改变长度。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5 解。** 当 $A$ 常值时每个 $hK_j$ 由 $X$ 和此前阶段代数坐标的平方递推，形为 $X(I-U_j^2/4)$。初始 $hK_1=X$ 为奇多项式，若先前阶段为奇多项式，则平方为偶多项式，乘 $X$ 仍奇，故各 $hK_j$ 及 $U_h$ 都是奇多项式。把 $h$ 换成 $-h$，即 $X\mapsto-X$，给 $U_{-h}=-U_h$，由 $\mathcal C(-U)=\mathcal C(U)^{-1}$ 得正逆步恰相消。状态依赖时反步的基点不同，阶段中的生成矩阵也改变，不能把它们视为同一个固定 $X$ 的多项式，因此不能用该证明推出一般对称性。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1 解。** 连续方程下 $\frac d{dt}\operatorname{tr}(W^r)=r\operatorname{tr}(W^{r-1}[B(W),W])=0$，因为迹中两个乘积通过循环恰相等；也可由连续相似式直接得出。离散步的 (47.5) 是明确的可逆矩阵共轭，故所有相似不变量都保持，包括可能有非平凡 Jordan 块的矩阵的相似类。这强于仅验证有限个迹的数值保持。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2 解。** $D^2=0$，所以 $(I-hD/2)^{-1}=I+hD/2$，Cayley 矩阵 $I+hD=e^{hD}$。$W_1=(I+hD)W_0(I-hD)=\begin{pmatrix}1&h\\0&2\end{pmatrix}$，恰等于连续相似流 $e^{hD}W_0e^{-hD}$。此例二阶以上的相似矩阵级数均因 $D^2=0$ 消失，所以一步为精确解；一般 $D$ 不满足此幂零条件时，方法并不精确。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3 解。** 将 (47.6) 相减得到 $W_1-W_0=h[D,Z]$，相加取一半得到 $(W_0+W_1)/2=Z-(h^2/4)DZD$。故 $Z-(W_0+W_1)/2=(h^2/4)DZD$，一般不为零。改成算术中点会改变隐式方程，原来的两端因子分解不再保证成立，不能据同一证明推断改后的方法等谱。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4 解。** $P_\pm=I\pm hD/2$ 满足 $P_\pm^T=P_\mp$ 且彼此交换。所以 $(P_+P_-^{-1})^T=P_+^{-1}P_-=(P_+P_-^{-1})^{-1}$，Cayley 矩阵正交。其行列式为 $\pm1$，由零步长时为一、在小步长连续知为一。令 $Q$ 为该正交矩阵，$W_1=QW_0Q^T$，有 $\operatorname{tr}(W_1^T W_1)=\operatorname{tr}(Q W_0^T W_0 Q^T)=\operatorname{tr}(W_0^T W_0)$，故 Frobenius 范数精确保持（其实无须 $W_0$ 对称）。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5 解。** 当 $D$ 固定且与 $W_0$ 交换，Cayley 矩阵为 $D$ 的有理函数，也与 $W_0$ 交换，所以 $W_1=\mathcal C(hD)W_0\mathcal C(hD)^{-1}=W_0$。辅助矩阵 $Z=(I-hD/2)^{-1}W_0(I+hD/2)^{-1}=W_0(I-h^2D^2/4)^{-1}$，一般不同于 $W_0$，例如 $D=I$、$W_0\ne0$ 时相差标量 $(1-h^2/4)^{-1}$。这说明精确固定点结论是关于两端状态的，而不是说正则辅助变量必须等于初值。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1 解。** (48.5) 得 $\{w_{12},w_{21}\}=w_{22}-w_{11}$，$\{w_{11},w_{12}\}=-w_{12}$。迹梯度分别为 $E_{21},E_{12},E_{11}$，交换子 $[E_{21},E_{12}]=E_{22}-E_{11}$，$[E_{11},E_{21}]=-E_{21}$。乘 $W$ 取迹恰得到前述两个结果。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2 解。** $dF(W)[V]=\operatorname{tr}(VW+WV)=2\operatorname{tr}(WV)$，所以 $B_F=2W$。故 $\{F,H\}=2\operatorname{tr}(W[W,B_H])=0$，由迹循环性可见两项抵消。与任意函数括号恒零的函数称为 Casimir；它在各 Hamilton 向量场沿线都为常数，等谱步也保持它。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3 解。** $B_H=D$ 恒定，令 $P_\pm=I\pm hD/2$。由 (48.7) 得
$Q_1=Q_0(P_-^T)^{-1}P_+^T$、$P_1=P_0P_+^{-1}P_-$。故
$W_1=Q_1^T P_1=P_+P_-^{-1}W_0P_+^{-1}P_-$。两个因子 $P_+,P_-$ 交换，右侧即 $\mathcal C(hD) W_0\mathcal C(hD)^{-1}$，核对相同 Cayley 相似。这里 $P_\pm$ 是用固定系数 $D$ 定义的辅助因子，不是共轭坐标 $P_0,P_1$。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4 解。** $[E_{12},W]=(\lambda_2-\lambda_1)E_{12}$、$[E_{21},W]=(\lambda_1-\lambda_2)E_{21}$。对角矩阵与 $W$ 交换，因此这两个非零向量 $v_1,v_2$ 张成二维切空间；又 $[E_{12},E_{21}]=E_{11}-E_{22}$，所以 $\omega(v_1,v_2)=\operatorname{tr}(W(E_{11}-E_{22}))=\lambda_1-\lambda_2$。两基向量上的矩阵为 $\begin{pmatrix}0&\lambda_1-\lambda_2\\-(\lambda_1-\lambda_2)&0\end{pmatrix}$，行列式 $(\lambda_1-\lambda_2)^2>0$，故非退化。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5 解。** 由两端矩阵直接展开，对角和均为 $1-h^2/2$，行列式均为 $-(1-h^2/2)^2$（也可由 $\det Z=-1$ 与两因子行列式各为 $1-h^2/2$ 得到）。非对角条目代入 $H=w_{12}^2w_{21}$，相减得 $2h^3-3h^5/8$，所以三次首项非零。迹及行列式是共轭不变量，Cayley 相似迫使它们精确保守；Hamilton 函数不是此例的相似类不变量，Poisson 性本身也不要求离散步精确保该 Hamilton 值，故互不矛盾。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1 解。** $\mu(F)(\xi)=\operatorname{tr}(C\xi F)=\operatorname{tr}(FC\xi)$；$\nu(F)(\xi)=\operatorname{tr}(CF\xi)$。故迹梯度表示分别为 $FC,CF$。用 $\mu(F)(F\xi F^{-1})=\operatorname{tr}(FCF\xi F^{-1})=\operatorname{tr}(CF\xi)$ 核对 (49.3)。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2 解。** 在叉乘识别下 $\operatorname{Ad}_{F_k}$ 为正交变换 $F_k$，对偶用点积转为 $m_{k+1}=F_k^Tm_k$。空间动量 $m_k\circ\operatorname{Ad}_{g_k^{-1}}$ 对应 $g_km_k$，所以 $g_{k+1}m_{k+1}=g_kF_kF_k^Tm_k=g_km_k$，归纳即任意步数均保持 $g_0m_0$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3 解。** 加法群中 $\mu=\nu=F/h+\gamma$，所以 $m'=m,F=h(m-\gamma),g'=g+h(m-\gamma)$。负步平移反号、动量不变，故严格对称；亦可直接检查 $\ell_{-h}(-F)=-F^2/(2h)-\gamma F=-\ell_h(F)$。新增项 $\gamma(g'-g)$ 沿序列求和只产生端点差，对固定端点驻值方程没有影响，但 Legendre 动量增加常数 $\gamma$。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4 解。** $\nabla m_1=e_1,\nabla m_2=e_2$，故 $\{m_1,m_2\}_-=-m\cdot(e_1\times e_2)=-m_3$。若 $C(m)=\|m\|^2$，则 $\nabla C=2m$，任何 $K$ 都满足 $\{C,K\}_-=-2m\cdot(m\times\nabla K)=0$，故 $C$ 是 Casimir。其非零正水平集为球面，体现出括号整体退化却在相应二维叶上非退化。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5 解。** 逆边的左平移 $\exp(t\xi)F^{-1}$ 的逆为 $F\exp(-t\xi)$，所以 $\ell_{-h}(\exp(t\xi)F^{-1})=-\ell_h(F\exp(-t\xi))$，于零点微分得逆边初动量为 $\nu_h(F)$。同理 $F^{-1}\exp(t\xi)$ 的逆为 $\exp(-t\xi)F$，故逆边末动量为 $\mu_h(F)$，且 $g'F^{-1}=g$。这些等式给出反向隐式方程的一个解；需在对应局部正则分支选择该解才能确保单值步互逆，不能选择任意另一大步隐式根。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1 解。** $\widehat\omega_{23}=-\omega_1,\widehat\omega_{31}=-\omega_2,\widehat\omega_{12}=-\omega_3$。左右乘对角 $J$ 再相加，各条目变成原值乘对应两特征值之和，故依次为 $-6\omega_1,-5\omega_2,-3\omega_3$，即 $\mathcal I=\operatorname{diag}(6,5,3)$，其它条目由反对称性确定，验证 (50.3)。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2 解。** 记 $t=\sin\vartheta$。$FJ-JF^T$ 的左上二维块为 $\begin{pmatrix}0&-(j_1+j_2)t\\(j_1+j_2)t&0\end{pmatrix}$，其余为零。故 $m=(0,0,(j_1+j_2)\sin\vartheta/h)$，且 $m'=F^Tm=m$。近零根 $\vartheta=\arcsin(hm_3/(j_1+j_2))$，在自变量绝对值严格小于一且靠近零时局部唯一，但不能由此断言全群上没有其它根。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3 解。** $AB$ 的零次、一次、二次分别为 $FF^T=I,JF^T-FJ=-W,-J^2$；$BA$ 则为 $F^TF=I,F^TJ-JF=-W',-J^2$。平方迹为 $\operatorname{tr}(W^2)+2\lambda\operatorname{tr}(WJ^2)+\lambda^2\operatorname{tr}(J^4)$。由于 $W$ 反对称而 $J^2$ 对称，$\operatorname{tr}(WJ^2)=0$，所以平方迹仅给已有的长度守恒和固定参数项，须到三次迹才出现 $W^2J^2$。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4 解。** $q=2+4+8=14,D=6\cdot5\cdot3=90$。式 (50.9) 的对角为 $(15,18,30)/90=(1/6,1/5,1/3)$，所以 $H(m)=m_1^2/12+m_2^2/10+m_3^2/6$。用给定不变量得 $2DH=21+14\cdot3=63$，所以 $H=63/180=7/20$。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5 解。** $\mathcal I=(3j-j)I=2jI$，故 $H=\|m\|^2/(4j)$。当 $m\ne0$，取绕单位轴 $m/\|m\|$ 的旋转 $F$，有 $F-F^T=2\sin\vartheta\,\widehat m/\|m\|$；选 $\vartheta=\arcsin(h\|m\|/(2j))$ 的近零根即满足 (50.2)。小步局部唯一性保证这就是选定分支，且 $F^Tm=m$；$m=0$ 时取近零解 $I$，同样保持。准确的连续构形增量则是角 $h\|m\|/(2j)$ 的右乘旋转，离散角为该量的反正弦，差的三次首项为 $(h\|m\|/(2j))^3/6$。故即使精确保动量与能量，一般也不精确表示时间流。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1 解。** Hessian 记 $B=S''(z)=B^T$。由两式，$u^T(Kv_t+Lv_x)=u^TBv$，$v^T(Ku_t+Lu_x)=v^TBu$。相减右端为零，且 $-v^TKu_t=u_t^TKv,\ -v^TLu_x=u_x^TLv$。把这些项合并为两个乘积导数，即 $\partial_t(u^TKv)+\partial_x(u^TLv)=0$。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2 解。** 左端 $(15-2)/(1/2)=26$。右端 $\delta_t a=4,\ \mu_t b=7/2,\ \mu_t a=2,\ \delta_t b=6$，故 $(\delta_t a)(\mu_t b)+(\mu_t a)(\delta_t b)=14+12=26$。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3 解。** 四节点取 $(a_0,a_1,a_2,a_3)=(w,-w,w,-w)$，$w$ 为任意非零实向量，则四个平均全为零。三节点时由平均为零得 $a_{j+1}=-a_j$，周期性给 $a_0=a_3=-a_0$，故 $a_0=0$，继而三个节点全为零。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4 解。** 非周期网格取节点 $0,\ldots,J$，方盒 $j=0,\ldots,J-1$。令 $\Omega_j^n=(\mu_xu_j^n)^TK(\mu_xv_j^n)$，$F_j^n=(\mu_tu_j^n)^TL(\mu_tv_j^n)$。式 (51.6) 为 $\delta_t\Omega_j^n+(F_{j+1}^n-F_j^n)/h=0$。乘 $h$ 对方盒求和即 $\delta_t(h\sum_j\Omega_j^n)=-(F_J^n-F_0^n)$。所以全行二形式每一步的改变量是 $-\tau(F_J^n-F_0^n)$；端点通量相等时改变量才为零。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5 解。** 四个角的坐标为 $(T\pm\tau/2,X\pm h/2)$，所有混合偏移或单独的一次偏移在平均后消失，平方偏移分别为 $\tau^2/4,h^2/4$，故 $\mu_t\mu_x z=TX+X^2+T^2+(\tau^2+h^2)/4$。时间差分先对 $t^2$ 项给 $2T$，对 $tx$ 项给 $x$，对 $x^2$ 项给零；再取空间平均得到 $\delta_t\mu_xz=2T+X=z_t(T,X)$。第二项误差恰为零，第一项误差确为二阶。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1 解。** 对周期求和重新编号得 $\langle Ea,b\rangle_h=\langle a,E^{-1}b\rangle_h$，故 $E^*=E^{-1}$。由于 $E^{-1}-I=-E^{-1}(E-I)$ 且 $I+E^{-1}=E^{-1}(I+E)$，利用平移多项式和逆的可交换性，可得 $D_h^*=(2/h)(E^{-1}-I)(I+E^{-1})^{-1}=-(2/h)(E-I)(I+E)^{-1}=-D_h$。于是 $\langle a,-D_h^2a\rangle_h=\langle D_ha,D_ha\rangle_h\ge0$。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2 解。** 最后一个盒式方程给 $\mu_t(q+c^2D_hu)=0$，即 $r^{n+1}=-r^n$。归纳得 $r^n=(-1)^nr^0$。另一方面第二式只依赖 $\mu_t q=-c^2D_h\mu_tu$，所以总是给出 (52.8)。残差不影响 $u,p$，但会导致辅助变量 $q$ 出现每步符号翻转的额外分量。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3 解。** 此处 $\theta=2\pi/5$，故 $\Omega=2\arctan(\tfrac12\tan(\pi/5))$，放大因子 $e^{i\Omega}$ 的模长恰为一。精确相位为 $\lambda\theta=\pi/5$。由于 $\tan(s)$ 在 $(0,\pi/2)$ 严格凸且 $\tan(0)=0$，$\tan(\pi/10)<\tfrac12\tan(\pi/5)$，取反正切后倍乘二得到 $\Omega>\pi/5$；正相位相对于精确值超前。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4 解。** 若 $\lambda=1$ 且 $-\pi<\theta<\pi$，则 $\arctan(\tan(\theta/2))=\theta/2$，正负相位都为 $\pm\theta$，零频亦有零相位。但连续非零解析模式的正频率特征向量在 $(u,p)$ 中可取 $(1,ic\theta/h)$，离散对应向量则为 $(1,ic\kappa_h)$。非零 $\theta$ 时 $\tan(\theta/2)\ne\theta/2$，所以两向量不同。初始连续正频率向量在离散系统中一般同时激发两个离散方向，即使两个特征相位各自都正确，也不保证该连续初值的逐步精确演进。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5 解。** $D_h$ 消去常量，故 $p_j^n=3,\ u_j^n=2+3n\tau$。初始辅助约束残差为零，故 $q_j^n=-c^2D_hu_j^n=0$。能量只剩常量速度项，$\mathcal E^n=9Jh/2$，所有 $n$ 相同；位移平均值增长不构成能量增长。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1 解。** $A=GG^T$ 对称正定，故 $G^TA^{-1}G$ 对称，$P$ 对称。$GP=G-AA^{-1}G=0$；若 $Gv=0$ 则 $Pv=v$。因此对任意 $v$，$Pv\in\ker G$ 且 $P(Pv)=Pv$，即幂等。其像恰为 $\ker G$，维数 $d-r$，故投影秩为 $d-r$。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2 解。** 新守恒矩阵为 $G'=AG$，常向量 $c$ 求导为零。因为 $A$ 可逆，$G'G'^T=A(GG^T)A^T$，其逆为 $(A^T)^{-1}(GG^T)^{-1}A^{-1}$。代入 (53.5) 后 $G'^T(G'G'^T)^{-1}G'=G^T(GG^T)^{-1}G$，故 $P'=P$；也可直接看到核空间不变，欧氏正交投影唯一。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3 解。** 离散梯度对中点向量场正交，退化为普通中点。$h\omega/2=1/2$，Cayley 旋转的余弦为 $(1-(1/2)^2)/(1+(1/2)^2)=3/5$，正弦为 $2(1/2)/(1+(1/2)^2)=4/5$。于是新点 $(3/5,4/5,3)$。第一守恒量为 $(9/25+16/25+9)/2=5$ 与初始相同，第二守恒量仍为三。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4 解。** 式 (53.8) 在旧点第一坐标零时变为 $G=\begin{pmatrix}-t^2&1&0\\0&0&1\end{pmatrix}$。位移第一坐标为 $t$，故核关系要求位移第二坐标为 $t^3$、第三为零；这保证新点 $(t,t^3,1)$ 同时保留两量。普通中点取第一坐标增量 $h$、第二为 $3h(h/2)^2=3h^3/4$，因此第一守恒量新值 $-h^3/4$，旧值零，变化量 $-h^3/4$。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5 解。** 设 $A=GM^{-1}G^T$，它正定。则 $GP_M=0$，且 $P_M$ 在 $\ker G$ 上为恒等，故幂等。同时 $MP_M=M-G^TA^{-1}G$ 对称，意味着它在 $M$ 内积下自伴随，正是该内积下的正交投影。例中 $M^{-1}G^T=(1,1/4)^T$，$A=5/4$，所以 $P_M(1,0)^T=(1,0)^T-\frac45(1,1/4)^T=(1/5,-1/5)^T$；普通投影为 $(1/2,-1/2)^T$。两者都落于同一核，但投影方向不同。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1 解。** 块方程 $u-2Nv=a,\ Ju=b$（$J=J_I$、$N=J^T$）给 $u=a+2Nv$。代入第二式得 $2JJ^T v=b-Ja$。因 $J$ 行满秩，求得 $v=\frac12(JJ^T)^{-1}(b-Ja)$，再由 $u=a+J^T(JJ^T)^{-1}(b-Ja)$。任意右端均有唯一解，矩阵可逆。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2 解。** 正向 $y=\Phi_h(x+N(x)\lambda)+N(y)\lambda$，故 $y-N(y)\lambda=\Phi_h(x+N(x)\lambda)$。用 $\Phi_{-h}=\Phi_h^{-1}$ 得 $\Phi_{-h}(y-N(y)\lambda)=x+N(x)\lambda$，即 $x=\Phi_{-h}(y+N(y)(-\lambda))+N(x)(-\lambda)$；并且 $I(x)=I(y)$。这恰以 $y$ 为旧点、$x$ 为新点、步长 $-h$、乘子 $-\lambda$ 满足原联立形式。由小分支唯一性，实际反步就是这组解。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3 解。** 一步为 $(X,Y)=(x+h,y+3h(x+h/2)^2)$，再用 $-h$ 时中点第一坐标 $X-h/2=x+h/2$，故第二坐标恰减回原增量，第一亦返回 $x$，即自伴随。守恒差为 $3h(x+h/2)^2-[(x+h)^3-x^3]=3hx^2+3h^2x+3h^3/4-(3hx^2+3h^2x+h^3)=-h^3/4$。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4 解。** 代入 $Y=X^3$ 给 $-h^3/4+\lambda+9h^4\lambda-27h^5\lambda^2+27h^6\lambda^3=0$。小分支先有 $\lambda=O(h^3)$，故除前两项之外的误差为 $O(h^7)$，得到 $\lambda=h^3/4+O(h^7)$。反向未修正第一坐标 $\widetilde X=-3h^2\lambda=O(h^5)$，反向守恒误差为 $h^3/4$，正常小投影给 $\widetilde\lambda=O(h^3)$，所以法向的第一分量造成 $-3\widetilde X^2\widetilde\lambda=O(h^{13})$，无法抵消既有的 $-\frac34h^5$ 首项。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5 解。** 若 $J_I$ 的两行独立，(54.4) 的乘子 Schur 矩阵 $2J_IJ_I^T$ 可逆。基础步守恒缺损 $O(h^5)$，由残差与局部逆的估计得乘子 $\lambda=O(h^5)$、末端与基础步的差 $y-\Phi_h(x)=O(h^5)$，因此局部误差仍为 $O(h^5)$，即四阶。联立第二式直接保证两量都保持；自伴随基础步正向与反向的联立方程只需交换端点并令 $h,\lambda$ 同时变号即可相互转换，局部唯一性给出对称性。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1 解。** 由于 $R_{\alpha}R_\beta=R_{\alpha+\beta}$，在大步的两个 $K_\delta$ 之间换成 $R_{\theta/m}^m$ 仍得到 $K_\delta R_\theta K_\delta$，失稳条件完全相同。完整脉冲子步则是 $S_{h/m}=K_{\delta/m}R_{\theta/m}K_{\delta/m}$，复合结果为 $(S_{h/m})^m$。子步首次达到正半周期时 $\theta/m=\pi$，故大步的相位为 $\theta=m\pi$。此时（55.4）的非零剪切量被重复 $m$ 次，仍有线性增长。由定理 55.2，首次开失稳带是 $m(\pi-\eta_1)<\theta<m\pi$。若子步幂有界，取其每第 $m$ 个幂亦有界；若子步有模长大于一的特征值，取第 $m$ 次幂只会把该模长提高到 $m$ 次方。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2 解。** Cayley–Hamilton 恒等式是 $S_h^2-2aS_h+I=0$，作用在 $z_n$ 上再取第一分量，便得到所需的递推。若 $s=\sin\theta\ne0$，则第一行 $x_{n+1}=ax_n+s y_n$ 给出 $y_n=(x_{n+1}-a x_n)/s$。在 $\theta=\pi$ 时第一行变为 $x_{n+1}=-x_n$，所以每个 $y_0$ 对应同一条位置序列 $x_n=(-1)^n x_0$。第二行仍依（55.4）给出 $(-1)^ny_n=y_0-2n\delta x_0$。因此位置序列的有界性既没有恢复动量，也没有排除其增长。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3 解。** 对 $\eta_k\in(0,\pi)$，$\tan(\eta_k/2)\ge\eta_k/2$，故（55.3）先给出 $0<\eta_k\le k\pi\varepsilon/(1+\varepsilon)$。对固定 $k$，可在零点展开 $2\tan(\eta_k/2)=\eta_k+O(\eta_k^3)$。代回得 $(1+\varepsilon)\eta_k=k\pi\varepsilon+O(\varepsilon^3)$，从而 $\eta_k=k\pi\varepsilon-k\pi\varepsilon^2+O(\varepsilon^3)$。实际步长区间为 $\bigl((k\pi-\eta_k)/\omega,k\pi/\omega\bigr)$，宽度 $\eta_k/\omega$；相位展开余项的常数允许依赖固定的 $k$，转换为时间后再乘 $1/\omega$。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4 解。** 滤波器在 $\theta=\pi$ 处为零，步矩阵是 $-I$，所以 $(-1)^n x_n=1$。精确振荡频率为 $\omega\sqrt{1+\varepsilon}$，且初速为零，故
$$
(-1)^n x(nh)=\cos\bigl(n\pi(\sqrt{1+\varepsilon}-1)\bigr).
$$
因为 $\sqrt{1+\varepsilon}-1=\varepsilon/(\sqrt{1+\varepsilon}+1)$ 且 $n_\varepsilon\varepsilon\to1$，该余弦的自变量趋于 $\pi/2$，数值和连续的两极限分别为 $1$ 和 $0$。相应时间随 $1/\varepsilon$ 增长，故这个差异不与固定时间二阶精度相矛盾。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5 解。** 将 $\cos(\omega t)$ 在该对称窗上积分再除以窗长 $|h|$，得到 $\widetilde\psi(\theta)=\operatorname{sinc}(\theta/2)$，在 $h=0$ 取 $1$。两个慢半步依然是 $V(\widetilde\psi(\theta)q)$ 的 Hamilton 流。$\widetilde\psi$ 为偶函数，把 $h$ 变号得到逆剪切，中间的 $R_\theta$ 同时取逆。因此组合保辛、可反步。二次模型的剪切系数为 $\widetilde\delta=\varepsilon\theta\widetilde\psi(\theta)^2/2$。若 $k$ 是正偶数则 $\widetilde\psi(k\pi)=0$，矩阵为 $I$。若 $k$ 是正奇数，则 $\widetilde\psi(k\pi)^2=4/(k\pi)^2$，$\widetilde\delta>0$，式（55.4）给出所有 $x_0\ne0$ 的动量线性增长。当 $\theta=\pi$，去掉交替符号后每步的有符号增量为 $-4\varepsilon x_0/\pi$，每单位物理时间的增量为 $-4\varepsilon\omega x_0/\pi^2$。

</div>
