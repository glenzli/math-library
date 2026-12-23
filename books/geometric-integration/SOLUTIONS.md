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
