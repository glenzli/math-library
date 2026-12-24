# 第六十八章　秩一 Weil 表示的线性提升：怎样用 Gauss 相位真正满足群乘法

上一章从 Heisenberg 表示的唯一性构造了辛群的射影 Weil 作用，并发现未归一相位的 Fourier 算子与剪切算子的乘积中可能出现 Gauss 标量。因此要从射影作用得到真正的线性表示，一个关键步骤是选择适当的标量归一并验证所有群关系。对于秩一的辛群，也就是有限域上的二阶特殊线性群，可以利用一个只有两种形式的矩阵正规式，使这一验证完全显式化。我们将先算出归一 Gauss 相位的平方以及对二次型缩放的行为，再选择三类基本算子的相位，逐条与矩阵关系核对，最后利用正规式的乘法归约严格证明它们构成普通群表示。

## 68.1 归一 Gauss 相位和二次字符

仍令 $F=\mathbb F_q$、$q$ 为奇素数幂，$\psi$ 是非平凡加法字符，$\eta$ 是非平凡二次乘法字符，扩展为 $\eta(0)=0$。定义
$$
 G(b)=\sum_{t\in F}\psi(-bt^2/2)\quad(b\in F^\times),
 \qquad \gamma=\frac{G(1)}{\sqrt q}.
$$
上一章已证明 $|G(1)|=\sqrt q$。现进一步核对参数缩放的关系
$$
 G(b)=\eta(b)G(1).
 \tag{68.1}
$$
确实，对给定 $u\in F$，$t^2=u$ 的解数为 $1+\eta(u)$（包括零的一个解）。所以
$$
 G(b)=\sum_{u\in F}(1+\eta(u))\psi(-bu/2)
     =\sum_{u\in F}\eta(u)\psi(-bu/2),
$$
其中常数项求和为零，因为字符非平凡且 $b\ne0$。换元 $v=bu$，二次字符给 $\eta(u)=\eta(b)^{-1}\eta(v)=\eta(b)\eta(v)$，证得式 (68.1)。

因为复共轭一个单位圆加法字符值等于代入负参数，$\overline{G(1)}=G(-1)=\eta(-1)G(1)$。结合 $|G(1)|^2=q$，得到
$$
 \boxed{\gamma^2=\eta(-1),\quad |\gamma|=1.}
 \tag{68.2}
$$
特别地 $\kappa=\gamma^{-1}$ 也满足 $\kappa^2=\eta(-1)$。上一章的秩一关系 $(\mathcal FC_1)^3=\gamma\mathcal F^2$ 暗示把 Fourier 变换乘上 $\kappa$ 是合适的归一。

## 68.2 选择相位后的基本算子

记 $G=\operatorname{SL}_2(F)$。在秩一时，辛形式的保持等价于行列式一，因为二元交错行列式在矩阵作用下乘以行列式，所以这是相应辛群。使用下面的矩阵生成元：
$$
 L(b)=\begin{pmatrix}1&0\\b&1\end{pmatrix},\quad
 H(a)=\begin{pmatrix}a&0\\0&a^{-1}\end{pmatrix},\quad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
参数满足 $a\in F^\times,b\in F$。它们生成整个 $G$；事实上 $J$ 将下三角幺幂群共轭为上三角幺幂群，故可用第六十章的矩阵生成论证。

在 $\mathcal V=\mathbb C^F$ 上作如下**已归一化**的算子选择：
$$
 \begin{aligned}
 (C_b f)(t)&=\psi(-bt^2/2)f(t),\\
 (D_a f)(t)&=\eta(a)f(a^{-1}t),\\
 (Sf)(t)&=\kappa q^{-1/2}\sum_{u\in F}\psi(tu)f(u).
 \end{aligned}
 \tag{68.3}
$$
它们仍然是酉算子。与上一章的显式实现相比，$D_a$ 增加了标量 $\eta(a)$，$S=\kappa\mathcal F$ 增加了 Gauss 相位；这些标量都不会改变对 Heisenberg 群的共轭关系，但会影响算子乘法能否精确成立。

先核对由矩阵乘法直接得到的一些基本关系及其对应算子关系：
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
头两个来自加法字符的乘法律及 $\eta$ 为乘法字符；第三个直接在齐次乘相位中将坐标 $t$ 替换为 $a^{-1}t$ 得到。第四个可通过换元核对：
$$
 \mathcal F(f(a^{-1}\cdot))(t)
 =q^{-1/2}\sum_v\psi(atv)f(v)=\mathcal Ff(at),
$$
再利用 $\eta(a)=\eta(a^{-1})$，就得对应的 $SD_a$ 关系。最后一条由 $\mathcal F^2 f(t)=f(-t)$ 与 $\kappa^2=\eta(-1)$ 直接成立。

## 68.3 最关键的 Bruhat 交换关系

对于任意非零 $b\in F$，矩阵乘法给
$$
 JL(b)J=L(-b^{-1})H(b)JL(-b^{-1}) .
 \tag{68.5}
$$
例如左端恰等于 $\begin{pmatrix}-1&b\\0&-1\end{pmatrix}$，而将右端各因子相乘也得到相同矩阵。对于 $b=0$，应单独使用 $J^2=H(-1)$，不能代入含 $b^{-1}$ 的式子。

需要证明选择 (68.3) 后，完全相同的关系没有残余的标量，即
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
第二步用 $-bu^2/2+(t+v)u
  =-b(u-(t+v)/b)^2/2+(t+v)^2/(2b)$ 完成平方；最后一步用 $G(b)=\eta(b)\sqrt q\,\gamma$ 与 $\kappa^2\gamma=\kappa$。

右侧 $C_{-b^{-1}}D_bSC_{-b^{-1}}$ 的核则为
$$
 \begin{aligned}
 &\psi(t^2/(2b))\eta(b)\,
   \kappa q^{-1/2}\psi(b^{-1}tv)\,\psi(v^2/(2b))\\
 &=\kappa\eta(b)q^{-1/2}\psi((t+v)^2/(2b)).
 \end{aligned}
$$
左右矩阵核精确相同，所以关系成立。证毕。

这个计算说明，Gauss 相位的选取不仅是在一个 $J,L(1)$ 的关系中偶然有效，而对每个非零剪切参数 $b$ 都统一有效。同时在 $b=0$ 时由已核对的 $S^2=D_{-1}$ 处理，无需引入除零表达式。

## 68.4 从两种矩阵正规式证明真正的群表示

为了确认已经核对的关系足以控制所有矩阵乘法，下面建立可直接归约的正规式。每个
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
第一类的矩阵为 $\begin{pmatrix}v&0\\uv&v^{-1}\end{pmatrix}$，给定 $g$ 后唯一地有 $v=a,u=c/a$。第二类的矩阵为
$$
 \begin{pmatrix}vw&v\\uvw-v^{-1}&uv\end{pmatrix}.
$$
给定 $g$ 且 $b\ne0$，必取 $v=b,w=a/b,u=d/b$，左下角自动等于 $(ad-1)/b=c$，由行列式一得到。故两个正常形均唯一。

定义 $U(g)$：在上述正规式中，将 $L(u),H(v),J,L(w)$ 顺序替换为 $C_u,D_v,S,C_w$，取算子乘积。需要证明这个定义给出群同态，而不只是给每个矩阵任意选一个实现。

为此观察正常形的**右乘生成元**可仅用 (68.4)–(68.5) 归约。对于下三角正常形 $L(u)H(v)$：

- 右乘 $L(b)$，利用 $H(v)L(b)=L(v^{-2}b)H(v)$，变为 $L(u+v^{-2}b)H(v)$。
- 右乘 $H(a)$，只将 $v$ 变为 $va$。
- 右乘 $J$，变为第二类 $L(u)H(v)JL(0)$。

对于第二类正常形 $L(u)H(v)JL(w)$：

- 右乘 $L(b)$，末参数变为 $w+b$。
- 右乘 $H(a)$，利用 $L(w)H(a)=H(a)L(a^2w)$ 与 $JH(a)=H(a^{-1})J$，变为 $L(u)H(va^{-1})JL(a^2w)$。
- 右乘 $J$，若 $w=0$，则 $J^2=H(-1)$，回到第一类 $L(u)H(-v)$；若 $w\ne0$，则应用 (68.5)，变为
$$
 L(u-v^{-2}/w)H(vw)JL(-w^{-1}).
$$

这些归约的全部矩阵关系都在 (68.4)–(68.6) 已严格逐条成立于相应算子。因此若 $r$ 是任一生成元，$U(g)$ 后乘其选定算子，恰可通过相同的关系化简为 $gr$ 的正规式的算子，得到 $U(gr)=U(g)U(r)$。单位矩阵的正规式给 $U(1)=I$，生成元的逆也在这些生成元产生的半群中（$L,H$ 通过改变参数取逆，$J$ 的逆为 $H(-1)J$）。于是对任意 $h$，表示成生成元的有限乘积并反复应用这一等式，得
$$
 U(gh)=U(g)U(h)\qquad(g,h\in G).
$$
这就严格证明了 $U$ 是真正的酉群表示。由于每个生成元的算子仍实现对应的 Heisenberg 自同构，它同时是前一章射影 Weil 作用的一个真正线性提升。

这一证明限于秩一有限域上的特殊线性群；对于更高秩的辛群，尚需核对相应更复杂的正规式和关系，不能直接认为本章的秩一归约已经证明一般秩定理。

## 习题

<div data-mb-exercise="ch68-ex01">

证明 $\overline{G(1)}=\eta(-1)G(1)$；结合 $|G(1)|=\sqrt q$，推出 $\gamma^2=\eta(-1)$ 与 $\kappa^2=\eta(-1)$。

</div>

<div data-mb-exercise="ch68-ex02">

从定义直接核对 $D_aC_bD_a^{-1}=C_{a^{-2}b}$ 以及 $S^2=D_{-1}$，解释二次字符标量在第二条关系中的作用。

</div>

<div data-mb-exercise="ch68-ex03">

在 $\mathbb F_5$ 中对矩阵
$$
 g=\begin{pmatrix}1&2\\1&3\end{pmatrix}
$$
核对行列式一，并由式 (68.7) 唯一求出它的第二类正常形的三个参数。

</div>

<div data-mb-exercise="ch68-ex04">

核对式 (68.5) 对所有 $b\ne0$ 的矩阵等式，并说明对应算子核在完成平方后为何都等于 $\kappa\eta(b)q^{-1/2}\psi((t+v)^2/(2b))$。

</div>

<div data-mb-exercise="ch68-ex05">

取 $F=\mathbb F_3$ 与标准加法字符 $\psi(x)=e^{2\pi ix/3}$。利用上一章的 $\gamma=i$，求 $S$ 的归一系数，核对 $S^2=D_{-1}$，并说明未归一的 $\mathcal F$ 在此关系中少了什么因子。

</div>
