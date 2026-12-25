# 第一百二十七章　Riemann 形式与复环面的极化

上一章将整数 $(1,1)$ 类表示成格上的整数交错双线性形式。这里证明一个几何上的充要条件：复环面能够嵌入射影空间，当且仅当存在严格正的整 $(1,1)$ 形式。充分性不仅需要知道存在一个上同调类，还必须实际建立全纯线丛。本章从格的作用构造带正曲率的线丛，再使用已经证明的 Kodaira 嵌入定理。

## 127.1　从交错形式得到 Hermitian 型

设 $T=V/\Lambda$ 如前，$E:V_{\mathbb R}\times V_{\mathbb R}\to\mathbb R$ 为交错双线性形式，满足
$$
 E(\Lambda,\Lambda)\subset\mathbb Z,\qquad
 E(Jv,Jw)=E(v,w),\qquad E(v,Jv)>0\quad(v\ne0).
\tag{127.1}
$$
这样的 $E$ 称为 Riemann 形式（本章取规范使 $E(v,Jv)>0$）。定义
$$
                         H(v,w)=E(v,Jw)-iE(v,w).
\tag{127.2}
$$
由 $J^2=-I$ 和 $J$ 不变性可得 $E(Jv,w)=-E(v,Jw)$。结合交错性，$E(v,Jw)=E(w,Jv)$，所以 $H(v,w)=\overline{H(w,v)}$。而
$$
                 H(Jv,w)=E(v,w)+iE(v,Jw)=iH(v,w),
$$
故 $H$ 对第一变量复线性、第二变量共轭线性，且 $H(v,v)=E(v,Jv)>0$。反过来，若 $H$ 是采取这一线性约定的正定 Hermitian 型，则 $E=-\operatorname{Im}H$ 为严格正的 $J$ 不变实交错形式；额外的格整性正是 $-\operatorname{Im}H(\Lambda,\Lambda)\subset\mathbb Z$。

## 127.2　半特征与全纯因子

要使平凡丛 $V\times\mathbb C$ 下降，需给每个格向量 $\lambda$ 指定无零全纯函数 $a_\lambda(z)$，使
$$
       (z,u)\longmapsto(z+\lambda,a_\lambda(z)u)
$$
为群作用，即 $a_0=1$ 且 $a_\mu(z+\lambda)a_\lambda(z)=a_{\lambda+\mu}(z)$。构造中首先选择函数 $\chi:\Lambda\to\{1,-1\}$ 满足
$$
            \chi(\lambda+\mu)=\chi(\lambda)\chi(\mu)(-1)^{E(\lambda,\mu)}.
\tag{127.3}
$$
它一般不是真正的字符。设格基为 $\lambda_1,\ldots,\lambda_{2g}$，置
$$
          \chi\left(\sum_a m_a\lambda_a\right)
                         =(-1)^{\sum_{a<b} m_am_b E(\lambda_a,\lambda_b)} .
$$
对另一组整数系数 $l_a$，指数在 $m+l$ 与 $m$、$l$ 之间的差为 $\sum_{a<b}(m_al_b+l_am_b)E(\lambda_a,\lambda_b)$，模 $2$ 等于 $E(\sum m_a\lambda_a,\sum l_a\lambda_a)$，故 (127.3) 成立，且 $\chi(0)=1$。

现在令
$$
            a_\lambda(z)=\chi(\lambda)\exp\left(
                            \pi H(z,\lambda)+\frac\pi2 H(\lambda,\lambda)
                                                 \right).
\tag{127.4}
$$
各 $a_\lambda$ 无零全纯，因为 $H$ 对第一变量复线性。检查乘法律的指数差：不计 $\chi$ 项，
$$
\begin{aligned}
 &\pi H(z+\lambda,\mu)+\tfrac\pi2 H(\mu,\mu)
      +\pi H(z,\lambda)+\tfrac\pi2 H(\lambda,\lambda)\\
 &\qquad-\pi H(z,\lambda+\mu)-\tfrac\pi2 H(\lambda+\mu,\lambda+\mu)\\
 &\hspace{24mm}=\tfrac\pi2 (H(\lambda,\mu)-H(\mu,\lambda))
      =\pi i\operatorname{Im}H(\lambda,\mu)=-\pi i E(\lambda,\mu).
\end{aligned}
$$
指数化得 $(-1)^{E(\lambda,\mu)}$，恰好由 (127.3) 消去，从而 (127.4) 满足群作用条件。因为底空间的格作用自由且适当不连续，对任何足够小的底图可选一个覆盖空间的全纯局部提升；相邻提升相差固定格向量，变换函数由 (127.4) 给出。于是商空间确实定义全纯线丛 $L_E\to T$。

## 127.3　曲率计算与射影性判据

在覆盖空间平凡丛上取度量
$$
                         \|(z,u)\|^2=|u|^2e^{-\pi H(z,z)}.
\tag{127.5}
$$
由于 $H(z+\lambda,z+\lambda)-H(z,z)=2\operatorname{Re}H(z,\lambda)+H(\lambda,\lambda)$，且 $|\chi(\lambda)|=1$，可直接检查
$$
                    |a_\lambda(z)u|^2e^{-\pi H(z+\lambda,z+\lambda)}
                              =|u|^2e^{-\pi H(z,z)}.
$$
所以该度量下降到 $T$。用 Chern 曲率的规范，得到
$$
                    \frac{iF_{L_E}}{2\pi}
                         =\frac i2\partial\bar\partial H(z,z).
\tag{127.6}
$$
将实向量 $v,w$ 代入右式，值为 $\tfrac i2(H(v,w)-H(w,v))=-\operatorname{Im}H(v,w)=E(v,w)$，即曲率给出原定义的 Riemann 形式。因 $E(v,Jv)>0$，曲率严格正。由第一百二十五章 Kodaira 嵌入定理，$T$ 可全纯嵌入有限维复射影空间。

反过来，若 $T$ 可全纯嵌入复射影空间，拉回 $\mathcal O(1)$ 的曲率除以 $2\pi$ 得严格正的闭实 $(1,1)$ 形式 $\eta$，其 de Rham 类为整数。对平移 $\rho_a:T\to T$，用紧实环面的 Haar 概率测度取平均
$$
                             \overline\eta=\int_T\rho_a^*\eta\,da .
$$
平移全纯且同伦于恒等映射（在覆盖空间取 $a$ 的任一提升，按实参数缩放给出同伦），故每个 $\rho_a^*\eta$ 仍严格正、闭、$(1,1)$ 型并有同一上同调类。对周期积分，紧性和光滑性允许交换积分次序，所以 $\overline\eta$ 也有原整数周期。平均是平移不变的常系数形式，且在任意非零切向量上的测试为严格正函数的平均，仍严格正。由第 126.3 节，它的交错系数形式 $E$ 满足 (127.1)。这就完整证明了复环面的全纯射影嵌入与 Riemann 形式存在的等价性。这里不需要完整的 Appell–Humbert 线丛分类定理；上面的构造只证明给定这样的 $E$ 时确实有一个所需线丛。

## 127.4　椭圆环面、乘积与极化类型

对 $\Lambda=\mathbb Z+\tau\mathbb Z$、$\operatorname{Im}\tau=b>0$，取 $H(v,w)=v\bar w/b$，则 $E(1,\tau)=-\operatorname{Im}(\bar\tau/b)=1$。在 $\lambda=m+n\tau$ 上可取 $\chi(\lambda)=(-1)^{mn}$。故每个椭圆环面都是射影的。对乘积环面，可以取各因子 $H_j$ 的直和，以及各整数交错形式的直和；仍有正性和整性，故乘积同样射影。

给定 Riemann 形式 $E$，称它给出一个极化；如果格上的同态 $\Lambda\to\operatorname{Hom}(\Lambda,\mathbb Z)$，$\lambda\mapsto E(\lambda,\cdot)$ 是同构，则称为主极化。这个条件可以直接在格基下检查：$E$ 的整数矩阵的行列式为 $\pm1$ 时其逆为整矩阵，反之整数逆迫使行列式为单位。对于一个椭圆环面，$dE$（$d$ 为正整数）对应矩阵 $\left(\begin{smallmatrix}0&d\\-d&0\end{smallmatrix}\right)$，行列式为 $d^2$，因此只有 $d=1$ 给主极化。更一般在乘积坐标对上若选权 $d_j>0$ 的直和极化，矩阵由这些二阶块组成，其行列式为 $(\prod_jd_j)^2$，且
$$
                      \int_T \frac{\overline\eta^g}{g!}
                                            =\prod_j d_j,
$$
这里 $\overline\eta=\sum_j d_j\eta_j$，$\eta_j$ 为上一章单位周期形式。后一计算只用各 $\eta_j^2=0$ 和乘积积分为 $1$。它把格矩阵的整数性质转化为线丛第一陈类的顶次交数。

## 习题

<div data-mb-exercise="ch127-ex01">

**练习 127.1。** 对 $E$ 满足 (127.1)，用 $J$ 不变性证明 (127.2) 为 Hermitian 型，并反向验证由 $H$ 恢复的 $E$ 满足 $E(v,Jv)=H(v,v)$。

</div>

<div data-mb-exercise="ch127-ex02">

**练习 127.2。** 设 $\Lambda=\mathbb Z+\tau\mathbb Z$，$E(1,\tau)=d\in\mathbb Z_{>0}$。写出 $\chi(m+n\tau)$，对 $(m,n)=(1,2)$ 与 $(m',n')=(3,1)$ 验证 (127.3)。

</div>

<div data-mb-exercise="ch127-ex03">

**练习 127.3。** 对 $\tau=i$ 和 $d>0$ 整数，取 $H(z,w)=d z\bar w$。按 (127.4) 写出 $a_1(z),a_i(z)$，核对沿 $1$ 与 $i$ 两条平移不同顺序的乘积相同，并验证度量不变性。

</div>

<div data-mb-exercise="ch127-ex04">

**练习 127.4。** 设 $T$ 为三个椭圆环面的乘积，取对角极化权 $(2,3,5)$，求整交错矩阵行列式、是否主极化及 $\int_Tc_1(L_E)^3$。

</div>

<div data-mb-exercise="ch127-ex05">

**练习 127.5。** 若 $E$ 是非零但仅半正的整 $J$ 不变交错形式，证明 (127.3)–(127.6) 的构造仍给出线丛和半正曲率。给一个乘积环面上的具体例子，并说明为何不能仅由此曲率应用 Kodaira 嵌入定理。

</div>

[本章习题解答](SOLUTIONS.md#第一百二十七章)
