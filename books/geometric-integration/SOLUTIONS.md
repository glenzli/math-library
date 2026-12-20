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
