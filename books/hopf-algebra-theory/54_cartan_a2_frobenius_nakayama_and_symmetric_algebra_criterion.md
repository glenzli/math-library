# 第五十四章　A₂ 玻色化的 Frobenius 配对与 Nakayama 自同构

上一章给出了普通 Hopf 代数 $H=R_N\#kG$ 的积分泛函，其中右积分恰好读取最高 PBW 基元和单位群元的系数。有限维 Hopf 代数的积分泛函给出非退化乘法配对，因此 $H$ 是 Frobenius 代数。然而这一配对一般不对称，两个因子的交换由一个 Nakayama 自同构控制。本章直接利用正规基算出该自同构在各生成元上的作用，并用中心群角色与内自同构判断什么时候这个 Frobenius 代数真正是对称代数。

## 54.1 乘法配对与右积分的非退化性

继续使用第 53 章的未提升截断玻色化 $H$，顶次基元记 $T=X^{N-1}Z^{N-1}Y^{N-1}$，最高总次数 $D=4(N-1)$，取上一章定义的右积分泛函 $\lambda=\lambda_r\in H^*$：
$$
 \lambda(Ta)=\delta_{a,1},\qquad
 \lambda(H_j)=0\quad(0\le j<D).
 \tag{54.1}
$$
定义乘法配对
$$
 B(u,v)=\lambda(uv).
$$
第十五章的有限 Hopf 积分定理直接证明对任何非零左积分泛函 $\lambda_\ell$，配对 $(u,v)\mapsto\lambda_\ell(uv)$ 非退化。右积分的同样结论可由反极推出：有限维 Hopf 代数的反极可逆（该章结论），而 $\lambda_\ell\circ S$ 是对偶代数的非零右积分，因为对偶反极为 $f\mapsto f\circ S$，反极将左积分线送到右积分线。由右积分线一维性，$\lambda$ 是它的非零标量倍。又
$$
 (\lambda_\ell\circ S)(uv)=\lambda_\ell(S(v)S(u)),
$$
所以交换配对槽并分别施加可逆线性映射 $S$ 保持非退化性。由此 $B$ 非退化。结合律还给 $B(uv,w)=B(u,vw)$，故 $H$ 是 Frobenius 代数。

这里选择读取单位群元的右积分是为了使具体计算简单，并不要求它是左积分，也不要求 $\lambda(1)=1$（事实上 $\lambda(1)=0$）。非退化性是乘积配对的性质，与取单位处的值是不同的条件。

## 54.2 Nakayama 自同构的定义及其方向

由有限维配对非退化，对任意 $u\in H$，存在唯一 $\nu(u)\in H$ 使得
$$
 \boxed{\lambda(uv)=\lambda(v\nu(u))\quad(\forall v\in H).}
 \tag{54.2}
$$
这里以将首个因子 $u$ 移到最后为约定，有些文献将反方向自同构称为 Nakayama 自同构，故我们明确等式的方向。

存在且唯一来自两个向量空间同构 $u\mapsto[v\mapsto\lambda(uv)]$ 与 $w\mapsto[v\mapsto\lambda(vw)]$；其复合给线性同构 $\nu$。并且
$$
 \begin{aligned}
 \lambda(uu'v)
 &=\lambda(u'v\nu(u))\\
 &=\lambda(v\nu(u)\nu(u')),
 \end{aligned}
$$
与 $\lambda(uu'v)=\lambda(v\nu(uu'))$ 比较，非退化性给 $\nu(uu')=\nu(u)\nu(u')$。同样 $\nu(1)=1$。所以 $\nu$ 是代数自同构。为了求它，只须对每个生成元找到一个满足 (54.2) 的候选，再在 PBW 基上检查等式；由唯一性即可确定。

## 54.3 群元的 Nakayama 作用

上一章已知 $aT=\theta(a)Ta$，其中 $\theta(g)=q^{-2},\theta(h)=1$，且任意群元次数为零。对任意 PBW 基元 $v=X^iZ^jY^\ell c$，$c\in G$，若总次数小于 $D$，左右乘群元均不改变次数，所以 $\lambda(av)=\lambda(va)=0$。若总次数等于 $D$，必有 $v=Tc$。此时
$$
 \lambda(av)=\theta(a)\lambda(Tac)
             =\theta(a)\delta_{ac,1},
 \qquad
 \lambda(v\theta(a)a)=\theta(a)\delta_{ca,1}.
$$
由于 $G$ 交换，两式相等。因此对任意 $a\in G$，
$$
 \boxed{\nu(a)=\theta(a)a,\qquad
        \nu(g)=q^{-2}g,\quad\nu(h)=h.}
 \tag{54.3}
$$
特别地，群代数上的 Nakayama 作用由模特征的逆给出（上一章按左积分右乘定义的 $\alpha=\theta^{-1}$）。这里无需从一般 Hopf Nakayama 公式推导方向，而是直接由乘法配对确定。

## 54.4 根元的 Nakayama 作用

为计算 $X,Y$ 的作用，仍在未提升的截断分次代数上。所有由 PBW 换序产生的项都保持总次数和右侧群元（当被移动的根元没有群元因子时），所以只有与待移动生成元相乘后总次数达到 $D$ 的元素、且最终群元为一时，才可能被 $\lambda$ 读出。

先处理 $X$。对 PBW 基元 $v=X^a Z^bY^c d$，其中 $d\in G$，有 $Xv=X^{a+1}Z^bY^c d$（若 $a+1=N$ 则为零）。因此
$$
 \lambda(Xv)=1
$$
当且仅当 $(a,b,c)=(N-2,N-1,N-1)$、$d=1$；其他情形为零。

另一方面右乘 $X$，先将群元移过，得到一个作用特征标因子而保留原群元 $d$，因此 $d\ne1$ 时即使有非零结果也会被 $\lambda$ 杀掉。取 $d=1$，使用第五十章的公式
$$
 Y^cX=XY^c-[c]_{q^{-1}}ZY^{c-1},
$$
可得
$$
 vX=q^{-b}X^{a+1}Z^bY^c
       -[c]_{q^{-1}}X^aZ^{b+1}Y^{c-1}.
$$
第二项无法达到 $T$，因为它的 $Y$ 指数至多 $N-2$（若 $c=0$ 则省略）。第一项达到 $T$ 的条件恰是上述条件，其系数为 $q^{-(N-1)}=q$。故对所有 PBW 基元成立
$$
 \lambda(Xv)=\lambda(vq^{-1}X).
$$
由唯一性得到 $\nu(X)=q^{-1}X$。

其次处理 $Y$。对于 $d=1$，利用
$$
 YX^a=X^aY-[a]_{q^{-1}}X^{a-1}Z
$$
与 $YZ=q^{-1}ZY$，得
$$
 Yv=q^{-b}X^aZ^bY^{c+1}
       -[a]_{q^{-1}}X^{a-1}Z^{b+1}Y^c.
$$
第二项的 $X$ 指数至多为 $N-2$，无法成为 $T$；第一项达到 $T$ 当且仅当 $(a,b,c)=(N-1,N-1,N-2)$，系数 $q^{-b}=q$。而 $vY$ 已按正规顺序乘到末尾，达到 $T$ 的相同条件下系数为一。若 $d\ne1$，两边仍均被 $\lambda$ 消去。因此
$$
 \lambda(Yv)=\lambda(vqY)
$$
对所有基元成立，故 $\nu(Y)=qY$。最后 $Z=XY-YX$，因 $\nu$ 保乘法，
$$
 \nu(Z)=(q^{-1}X)(qY)-(qY)(q^{-1}X)=Z.
$$
综上根元作用为
$$
 \boxed{\nu(X)=q^{-1}X,\qquad \nu(Y)=qY,\qquad \nu(Z)=Z.}
 \tag{54.4}
$$
对不同根元的倍数并不相同，常数相位既有正次也有负次。若只看最高总次数存在，不能猜测 Nakayama 作用等于所有根元同倍数缩放。

## 54.5 Frobenius 代数何时是对称的

有限维 $k$ 代数称为对称代数，若存在一个线性泛函 $\mu$ 使 $(u,v)\mapsto\mu(uv)$ 非退化且对称。对于已经具有某个 Frobenius 泛函 $\lambda$ 的代数，对称性和 Nakayama 自同构是否为内自同构恰等价。为明确方向，给出简短证明。

若 $\nu(u)=pup^{-1}$，$p\in H^\times$，令 $\mu(z)=\lambda(zp^{-1})$。因右乘 $p^{-1}$ 可逆，配对仍非退化，且
$$
 \mu(uv)=\lambda(uvp^{-1})
 =\lambda(vp^{-1}\nu(u))
 =\lambda(vup^{-1})=\mu(vu).
$$
因此为对称代数。反之若存在对称 Frobenius 泛函 $\mu$，利用 $\lambda$ 非退化可唯一写成 $\mu(z)=\lambda(zc)$。$c$ 必可逆：如果右乘 $c$ 不可逆，则有限维性保证它有非零核元素 $v$，于是 $vc=0$、$\mu(uv)=0$ 对所有 $u$ 成立，违反非退化性；一旦右乘 $c$ 为线性同构，存在 $u$ 使 $uc=1$，相应左乘 $c$ 单射并由有限维性满射，得到双侧逆。对任意 $u,v$，对称性给
$$
 \lambda(uvc)=\lambda(vuc),
$$
而左侧又是 $\lambda(vc\nu(u))$。非退化性推出 $c\nu(u)=uc$，即 $\nu(u)=c^{-1}uc$ 为内自同构。

现在应用于 $H$。设 $H_{>0}=\bigoplus_{d>0}H_d$。由于总次数分次，$H_{>0}$ 是双边理想，且其足够高次幂为零（高于 $D$ 的总次数部分为零）。商代数 $H/H_{>0}=kG$ 为交换代数。任何由可逆元共轭的内自同构在这个商上恒为恒等：可逆元的像仍可逆，而在交换商中共轭没有作用。由 (54.3)，Nakayama 自同构在该商上把 $g$ 送为 $q^{-2}g$，若 $q^{-2}\ne1$，其作用非恒等，所以 $\nu$ 不可能是内自同构。由 $q$ 阶为 $N$，这排除全部 $N>2$ 的情况。

若 $N=2$，$q=-1$，(54.3) 表明 $\nu$ 固定所有群元；(54.4) 表明 $X,Y$ 均取负，$Z$ 不变。第 53 章求得 $S^2=\operatorname{Ad}_{g^{-2}h^{-1}}$，其生成元上的作用为 $X\mapsto q^{-1}X=-X$、$Y\mapsto q^{-1}Y=-Y$、$Z\mapsto q^{-2}Z=Z$ 并固定群元。因此此时 $\nu=S^2$，为内自同构，从而存在对称 Frobenius 泛函。综合得到
$$
 \boxed{H\text{ 是对称代数}\quad\Longleftrightarrow\quad N=2.}
 \tag{54.5}
$$
在 $N=2$ 而 $M>1$ 时，虽然 $H^*$ 不是幺模 Hopf 代数（前章结论），$H$ 作为普通代数仍然是对称的。不要把对称代数性质误解为原代数及对偶代数同时幺模；这里的证明使用的是 Frobenius 形式和内自同构。

## 习题

<div data-mb-exercise="ch54-ex01">

令 $N=3$，求 Nakayama 自同构 $\nu$ 在 $g,h,X,Y,Z$ 上的作用，并计算它在顶次基元 $T=X^2Z^2Y^2$ 上的作用。

</div>

<div data-mb-exercise="ch54-ex02">

令 $N\ge2$。计算 $\lambda(Xv)$ 和 $\lambda(vX)$，其中 $v=X^{N-2}Z^{N-1}Y^{N-1}$，核对两者之比与 $\nu(X)$ 的关系。

</div>

<div data-mb-exercise="ch54-ex03">

计算 $\lambda(Yw)$ 与 $\lambda(wY)$，其中 $w=X^{N-1}Z^{N-1}Y^{N-2}$，并核对 $\nu(Y)$ 的系数。

</div>

<div data-mb-exercise="ch54-ex04">

假设 $N=2,M=2$，令 $p=g^{-2}h^{-1}$。用 $\mu(z)=\lambda(zp^{-1})$ 构造一个对称 Frobenius 泛函，并确定它在顶次群基元 $Ta$ 上的非零位置。

</div>

<div data-mb-exercise="ch54-ex05">

当 $N>2$ 时证明 $\nu$ 不可能是内自同构，即使允许共轭元为不齐次的任意可逆元素。说明证明如何避免了只检查群状共轭元的不足。

</div>
