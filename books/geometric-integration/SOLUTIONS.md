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
