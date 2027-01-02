# 第六十八章　秩一 Weil 表示的线性提升：怎样用 Gauss 相位真正满足群乘法

本章构造秩一有限 Weil 表示的线性提升。首先计算归一化二次 Gauss 和的平方及参数缩放公式，再选取三类基本酉算子的标量因子，验证其与辛矩阵之间的乘法关系相容。最后利用二阶特殊线性群的两类 Bruhat 正规形及右乘生成元的归约，证明所得映射构成群表示。

## 68.1 归一 Gauss 相位和二次字符

仍令 $F=\mathbb F_q$、$q$ 为奇素数幂，$\psi$ 是非平凡加法字符，$\eta$ 是非平凡二次乘法字符，扩展为 $\eta(0)=0$。定义
$$
 G(b)=\sum_{t\in F}\psi(-bt^2/2)\quad(b\in F^\times),
 \qquad \gamma=\frac{G(1)}{\sqrt q}.
$$
上一章已证明 $|G(1)|=\sqrt q$。下面证明参数缩放的关系
$$
 G(b)=\eta(b)G(1).
 \tag{68.1}
$$
对任意 $u\in F$，$t^2=u$ 的解的数目为 $1+\eta(u)$（零点也包括在内）。所以
$$
 G(b)=\sum_{u\in F}(1+\eta(u))\psi(-bu/2)
     =\sum_{u\in F}\eta(u)\psi(-bu/2),
$$
其中不含二次字符的求和项为零，因为字符非平凡且 $b\ne0$。换元 $v=bu$，由二次字符的乘法性得 $\eta(u)=\eta(b)^{-1}\eta(v)=\eta(b)\eta(v)$，证得式 (68.1)。

由于加法字符的复共轭等于在负参数处的值，$\overline{G(1)}=G(-1)=\eta(-1)G(1)$。结合 $|G(1)|^2=q$，得到
$$
 \boxed{\gamma^2=\eta(-1),\quad |\gamma|=1.}
 \tag{68.2}
$$
特别地 $\kappa=\gamma^{-1}$ 也满足 $\kappa^2=\eta(-1)$。上一章的秩一关系 $(\mathcal FC_1)^3=\gamma\mathcal F^2$ 表明可尝试将 Fourier 变换乘以 $\kappa$ 作为相位归一化。

## 68.2 选择相位后的基本算子

记 $G=\operatorname{SL}_2(F)$。在秩一辛空间 $F^2$ 中，标准辛形式就是二元行列式，任意可逆矩阵 $g$ 满足 $\omega(gv,gw)=\det(g)\omega(v,w)$，故保持辛形式的矩阵恰是行列式为一的矩阵。取下列矩阵生成元：
$$
 L(b)=\begin{pmatrix}1&0\\b&1\end{pmatrix},\quad
 H(a)=\begin{pmatrix}a&0\\0&a^{-1}\end{pmatrix},\quad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
参数满足 $a\in F^\times,b\in F$。它们生成整个 $G$；因为 $J$ 将下三角幺幂群共轭为上三角幺幂子群，故可应用第六十章的矩阵生成论证。

在 $\mathcal V=\mathbb C^F$ 上定义如下**归一化**算子：
$$
 \begin{aligned}
 (C_b f)(t)&=\psi(-bt^2/2)f(t),\\
 (D_a f)(t)&=\eta(a)f(a^{-1}t),\\
 (Sf)(t)&=\kappa q^{-1/2}\sum_{u\in F}\psi(tu)f(u).
 \end{aligned}
 \tag{68.3}
$$
它们仍是酉算子。与上一章的显式实现相比，$D_a$ 引入了标量 $\eta(a)$，$S=\kappa\mathcal F$ 增加了 Gauss 相位；这些标量不改变对 Heisenberg 群的共轭关系，但影响所选算子之间的乘法关系。

首先验证以下基本矩阵关系及对应的算子关系：
$$
 \begin{array}{ll}
 L(b)L(c)=L(b+c),& C_bC_c=C_{b+c},\\
 H(a)H(d)=H(ad),& D_aD_d=D_{ad},\\
 H(a)L(b)H(a)^{-1}=L(a^{-2}b),&
 D_aC_bD_a^{-1}=C_{a^{-2}b},\\
 JH(a)=H(a^{-1})J,& SD_a=D_{a^{-1}}S,\\
 J^2=H(-1),& S^2=D_{-1}.
 \end{array}
 \tag{68.4}
$$
前两个算子关系分别由加法字符和二次字符的乘法性及坐标变换的复合得到，其中 $C_0=D_1=I$。对第三个，$D_a^{-1}=D_{a^{-1}}$，标量 $\eta(a)\eta(a^{-1})=1$，而二次相位在替换 $t\mapsto a^{-1}t$ 后变为 $\psi(-a^{-2}bt^2/2)$，故对应 $C_{a^{-2}b}$。第四个关系可由以下换元证明：
$$
 \mathcal F(f(a^{-1}\cdot))(t)
 =q^{-1/2}\sum_v\psi(atv)f(v)=\mathcal Ff(at),
$$
再利用 $\eta(a)=\eta(a^{-1})$，得 $SD_a$ 关系。最后一条由 $\mathcal F^2 f(t)=f(-t)$ 与 $\kappa^2=\eta(-1)$ 直接成立。

## 68.3 最关键的 Bruhat 交换关系

对于任意非零 $b\in F$，矩阵乘法给
$$
 JL(b)J=L(-b^{-1})H(b)JL(-b^{-1}) .
 \tag{68.5}
$$
左端为 $\begin{pmatrix}-1&b\\0&-1\end{pmatrix}$，右端矩阵乘积亦为此矩阵。对于 $b=0$，应单独使用 $J^2=H(-1)$，不适用含 $b^{-1}$ 的式子。

下面证明归一化算子 (68.3) 满足完全相同的关系，即
$$
 \boxed{SC_bS=C_{-b^{-1}}D_bSC_{-b^{-1}},\qquad b\ne0.}
 \tag{68.6}
$$

**证明。** 左侧算子在 $t,v$ 处的核为
$$
 \begin{aligned}
 (SC_bS)(t,v)
 &=\frac{\kappa^2}{q}\sum_{u\in F}
             \psi(tu-bu^2/2+uv)\\
 &=\frac{\kappa^2}{q}G(b)
       \psi((t+v)^2/(2b))\\
 &=\kappa\eta(b)q^{-1/2}\psi((t+v)^2/(2b)).
 \end{aligned}
$$
第二个等号由 $-bu^2/2+(t+v)u
  =-b(u-(t+v)/b)^2/2+(t+v)^2/(2b)$ 完成平方；最后一步用 $G(b)=\eta(b)\sqrt q\,\gamma$ 与 $\kappa^2\gamma=\kappa$。

右侧 $C_{-b^{-1}}D_bSC_{-b^{-1}}$ 的核则为
$$
 \begin{aligned}
 &\psi(t^2/(2b))\eta(b)\,
   \kappa q^{-1/2}\psi(b^{-1}tv)\,\psi(v^2/(2b))\\
 &=\kappa\eta(b)q^{-1/2}\psi((t+v)^2/(2b)).
 \end{aligned}
$$
左右两端的矩阵核相同，所以关系成立。证毕。

上述计算表明，Gauss 相位归一化不仅适用于 $J,L(1)$ 的关系，而且对任一非零剪切参数 $b$ 均成立。同时在 $b=0$ 时由已核对的 $S^2=D_{-1}$ 处理，不涉及含零分母的表达式。

## 68.4 从两种矩阵正规式证明真正的群表示

为证明上述关系足以确定群乘法，下面建立矩阵的 Bruhat 正规形。每个
$g=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in G$
有且仅有以下形式之一：
$$
 \begin{cases}
 L(u)H(v),& b=0,\\
 L(u)H(v)JL(w),& b\ne0,
 \end{cases}
 \qquad v\in F^\times,\ u,w\in F.
 \tag{68.7}
$$
第一类的矩阵为 $\begin{pmatrix}v&0\\uv&v^{-1}\end{pmatrix}$，给定 $g$ 后唯一确定 $v=a,u=c/a$。第二类的矩阵为
$$
 \begin{pmatrix}vw&v\\uvw-v^{-1}&uv\end{pmatrix}.
$$
给定 $g$ 且 $b\ne0$，唯一确定 $v=b,w=a/b,u=d/b$，左下角等于 $(ad-1)/b=c$，由行列式一得到。故两类正规形均唯一确定。

定义 $U(g)$：在上述正规形中，将 $L(u),H(v),J,L(w)$ 依次替换为 $C_u,D_v,S,C_w$，取算子乘积。下面证明该定义给出群同态。

考察正规形的**右乘生成元**仅需利用 (68.4)–(68.5) 归约。对于下三角正规形 $L(u)H(v)$：

- 右乘 $L(b)$，利用 $H(v)L(b)=L(v^{-2}b)H(v)$，变为 $L(u+v^{-2}b)H(v)$。
- 右乘 $H(a)$，只将 $v$ 变为 $va$。
- 右乘 $J$，变为第二类 $L(u)H(v)JL(0)$。

对于第二类正规形 $L(u)H(v)JL(w)$：

- 右乘 $L(b)$，末参数变为 $w+b$。
- 右乘 $H(a)$，利用 $L(w)H(a)=H(a)L(a^2w)$ 与 $JH(a)=H(a^{-1})J$，变为 $L(u)H(va^{-1})JL(a^2w)$。
- 右乘 $J$，若 $w=0$，则 $J^2=H(-1)$，回到第一类 $L(u)H(-v)$；若 $w\ne0$，则应用 (68.5)，变为
$$
 L(u-v^{-2}/w)H(vw)JL(-w^{-1}).
$$

上述每一步正规形归约只使用 (68.4)–(68.6) 已同时验证的矩阵关系与算子关系；其中 $C_0=D_1=I$。任取一个生成元 $r$，其由正规形定义的 $U(r)$ 与选定的基本算子相同（尤其 $J=L(0)H(1)JL(0)$，故 $U(J)=S$）。因此 $U(g)U(r)$ 可按同样关系逐步归约为唯一的 $gr$ 的正规形所对应算子，即 $U(gr)=U(g)U(r)$。单位矩阵正规形为 $L(0)H(1)$，故 $U(1)=I$。生成元的逆仍能写成生成元的有限乘积：$L(b)^{-1}=L(-b)$、$H(a)^{-1}=H(a^{-1})$、$J^{-1}=H(-1)J$。于是任意 $h$ 均可表示为生成元的有限乘积，连续应用右乘等式得到
$$
 U(gh)=U(g)U(h)\qquad(g,h\in G).
$$
故 $U:G\to U(\mathcal V)$ 是酉群表示。对于每类生成元 $r$，其归一算子满足 $U(r)\rho(k)U(r)^{-1}=\rho(\alpha_r(k))$，因为它仅与上一章的酉实现相差非零标量。对任意 $g$ 写为生成元的有限乘积，依次取共轭并使用自同构乘法 $\alpha_g\alpha_h=\alpha_{gh}$，便得 $U(g)\rho(k)U(g)^{-1}=\rho(\alpha_g(k))$。因此这是射影 Weil 表示的一个线性提升。

这一证明限于秩一有限域上的特殊线性群；对于更高秩的辛群，本章的秩一正规形论证并不直接适用，需另行证明。

## 习题

<div data-mb-exercise="ch68-ex01">

证明 $\overline{G(1)}=\eta(-1)G(1)$；结合 $|G(1)|=\sqrt q$，推出 $\gamma^2=\eta(-1)$ 与 $\kappa^2=\eta(-1)$。

</div>

<div data-mb-exercise="ch68-ex02">

从定义验证 $D_aC_bD_a^{-1}=C_{a^{-2}b}$ 以及 $S^2=D_{-1}$，解释二次字符标量在第二条关系中的作用。

</div>

<div data-mb-exercise="ch68-ex03">

在 $\mathbb F_5$ 中对矩阵
$$
 g=\begin{pmatrix}1&2\\1&3\end{pmatrix}
$$
验证其行列式为一，并由式 (68.7) 唯一求出它的第二类正规形的三个参数。

</div>

<div data-mb-exercise="ch68-ex04">

验证式 (68.5) 对所有 $b\ne0$ 的矩阵等式，并说明对应算子核在完成平方后为何都等于 $\kappa\eta(b)q^{-1/2}\psi((t+v)^2/(2b))$。

</div>

<div data-mb-exercise="ch68-ex05">

取 $F=\mathbb F_3$ 与标准加法字符 $\psi(x)=e^{2\pi ix/3}$。利用上一章的 $\gamma=i$，求 $S$ 的归一系数，验证 $S^2=D_{-1}$，并说明未归一的 $\mathcal F$ 在此关系中缺少哪个标量因子。

</div>
