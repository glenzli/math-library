# 习题解答

## 第一章

<div data-mb-solution="groups-permutation-generators-answer" data-mb-for="groups-permutation-generators">

**解答 1.1.** 计算 $sc$ 时，$1$ 先到 $2$ 再到 $1$，$2$ 到 $3$，$3$ 到 $2$，故 $sc=(2\,3)$。计算 $cs$ 时，$1$ 到 $3$，$2$ 回到 $2$，$3$ 到 $1$，故 $cs=(1\,3)$。由 $c$ 本身生成的子群有 $e,c,c^2$ 三个元素。$s$ 有阶 $2$，而该子群的两个非单位元都有阶 $3$，故 $s$ 不在其中。三项 $s,sc,sc^2$ 两两不同，由左消去可知。它们与 $e,c,c^2$ 中各元素均不相同，否则右乘相应的 $c$ 的逆幂即得 $s\in\langle c\rangle$。这六个元素都在 $\langle\{s,c\}\rangle$ 中，而三元集合的置换的个数为 $3\cdot2\cdot1=6$，故等式成立。

</div>

<div data-mb-solution="groups-integer-generators-answer" data-mb-for="groups-integer-generators">

**解答 1.2.** 所有由 $18,30$ 所形成的整数线性组合都在 $6\mathbb Z$ 中，因为两项都被 $6$ 整除。另一方面，$2\cdot18-30=6$ 属于生成的子群，由加法及取逆封闭性可得任意 $6$ 的倍数。因此 $\langle\{18,30\}\rangle=6\mathbb Z$。

</div>

<div data-mb-solution="groups-integer-homomorphisms-answer" data-mb-for="groups-integer-homomorphisms">

**解答 1.3.** 令 $a=f(1)$。群同态保持整数倍，故任意 $n\in\mathbb Z$ 有 $f(n)=na$。反之，任意 $a\in\mathbb Z$ 给出保持加法的映射 $n\mapsto na$，因此这些恰是全部同态。像为 $a\mathbb Z$；若 $a=0$，核为 $\mathbb Z$；若 $a\ne0$，由整数无零因子知核为 $\{0\}$。因此单射当且仅当 $a\ne0$，满射当且仅当 $a\mathbb Z=\mathbb Z$，即 $a=\pm1$。

</div>

<div data-mb-solution="groups-subgroup-union-answer" data-mb-for="groups-subgroup-union">

**解答 1.4.** 若一个子群包含另一个，并集就是较大的子群。反之，假设两个子群互不包含，取 $h\in H\setminus K$ 与 $k\in K\setminus H$。若 $hk\in H$，左乘 $h^{-1}$ 得 $k\in H$，矛盾。若 $hk\in K$，右乘 $k^{-1}$ 得 $h\in K$，也矛盾。故 $hk$ 不在并中，并集无法对乘法封闭。

</div>

## 第二章

<div data-mb-solution="quotient-index-two-answer" data-mb-for="quotient-index-two">

**解答 2.1.** 当 $g\in H$ 时 $gH=H=Hg$。若 $g\notin H$，因为有两个左陪集，$gH$ 是 $H$ 的补集。取逆得到左右陪集的双射，故右陪集也有两个，$Hg$ 同样是 $H$ 的补集。因此 $gH=Hg$，$H$ 正规。令 $a=gH$ 是另一陪集。$H$ 是单位元，且 $a^{-1}$ 是与 $H$ 不同的元素，故只能是 $a$。因此 $a^2=H$，商群与 $\mathbb Z/2\mathbb Z$ 同构。

</div>

<div data-mb-solution="quotient-modular-map-answer" data-mb-for="quotient-modular-map">

**解答 2.2.** 若规则良定义，$[0]_m=[m]_m$ 在目标群中也必须同值，故 $n\mid m$。若 $n\mid m$，两个整数同余模 $m$ 必然同余模 $n$，故规则良定义且保持加法。每个 $[b]_n$ 都是 $[b]_m$ 的像，因而像为整个 $\mathbb Z/n\mathbb Z$。核为所有 $[a]_m$ 中 $n\mid a$ 的类，即由 $[n]_m$ 生成的子群，含 $m/n$ 个元素。

</div>

<div data-mb-solution="quotient-intersection-example-answer" data-mb-for="quotient-intersection-example">

**解答 2.3.** $4$ 和 $6$ 的整数线性组合都是偶数，而 $6-4=2$，故 $H+N=2\mathbb Z$。同时被 $4$ 和 $6$ 整除的整数是 $12$ 的倍数，因此 $H\cap N=12\mathbb Z$。定理 2.6 在这里得到

$$
4\mathbb Z/12\mathbb Z\longrightarrow 2\mathbb Z/6\mathbb Z,\qquad
4k+12\mathbb Z\longmapsto 4k+6\mathbb Z.
$$

源群中的三个陪集代表 $0,4,8$ 分别映至目标群中用 $0,4,2$ 代表的陪集。

</div>

<div data-mb-solution="quotient-internal-product-answer" data-mb-for="quotient-internal-product">

**解答 2.4.** 对 $h\in H,n\in N$，交换子 $hnh^{-1}n^{-1}$ 属于 $N$，因为 $hnh^{-1}\in N$，也属于 $H$，因为 $nh^{-1}n^{-1}\in H$。交只有 $e$，故 $hn=nh$。这使乘法映射 $H\times N\to G$ 成为同态，且 $HN=G$ 保证满射。若 $hn=e$，则 $h=n^{-1}\in H\cap N=\{e\}$，因而 $h=n=e$。核平凡使映射单射，故它是同构。

</div>

## 第三章

<div data-mb-solution="actions-cube-answer" data-mb-for="actions-cube">

**解答 3.1.** 所有二元子集均可由某个置换将 $\{1,2\}$ 映至，故轨道就是全体二元子集，基数为 $\binom42=6$。稳定子恰为保持 $\{1,2\}$ 及其补集 $\{3,4\}$ 各自不变的置换，因而同构于 $S_2\times S_2$，阶为 $2!\cdot2!=4$。轨道–稳定子公式亦得 $|S_4|/6=24/6=4$。

</div>

<div data-mb-solution="actions-sylow-twenty-answer" data-mb-for="actions-sylow-twenty">

**解答 3.2.** Sylow $5$-子群数整除 $4$ 且模 $5$ 余 $1$，故恰有一个。共轭将它映至自身，故正规。任一非单位元的阶整除 $5$ 且大于1，故它生成整个子群。

</div>

<div data-mb-solution="actions-order-square-answer" data-mb-for="actions-order-square">

**解答 3.3.** 非平凡中心的阶只能为 $p$ 或 $p^2$。若中心为全群即成立；否则 $G/Z(G)$ 有素数阶，因而循环。设 $gZ(G)$ 生成它，则全群中的任意两个元素可写成 $g^i z$ 与 $g^j w$，中心元素与一切因子交换，故两元素可交换。

</div>

## 第四章

<div data-mb-solution="free-cyclic-presentation-answer" data-mb-for="free-cyclic-presentation">

**解答 4.1.** 任意字是 $t^k$，按模 $m$ 归约后至多有 $m$ 个可能的代表元。令 $t$ 映至加法群 $\mathbb Z/m\mathbb Z$ 的 $[1]$，关系成立，产生满同态。目标恰含 $m$ 个元素，故这些代表元两两不同。

</div>

<div data-mb-solution="free-abelianization-answer" data-mb-for="free-abelianization">

**解答 4.2.** 将字母分别映至 $(1,0),(0,1)$，得到取值于 $\mathbb Z^2$ 的同态且诱导出阿贝尔化上的同态。反向映射 $(m,n)$ 到阿贝尔化中的 $a^mb^n$，由交换性知为同态。两个复合映射分别固定相应生成元，故为恒等。

</div>

<div data-mb-solution="free-nonsplit-cyclic-answer" data-mb-for="free-nonsplit-cyclic">

**解答 4.3.** 第一个中间同态 $i:\mathbb Z/2\mathbb Z\to\mathbb Z/4\mathbb Z$，$[k]_2\mapsto[2k]_4$，因 $2\mid(k-k')$ 蕴含 $4\mid2(k-k')$ 而良定义，保持加法且单射。第二个 $q:[k]_4\mapsto[k]_2$ 是满同态，其核为 $\{[0]_4,[2]_4\}=\operatorname{im}i$，故确为短正合列。若分裂，存在同态截面 $s$ 满足 $q\circ s=\operatorname{id}$，故 $s([1]_2)$ 为 $[1]_4$ 或 $[3]_4$；两者均为4阶元素，而同态将阶2元素映成阶整除2的元素，矛盾。故该短正合列不分裂。

</div>

## 第五章

<div data-mb-solution="rings-upper-triangular-answer" data-mb-for="rings-upper-triangular">

**解答 5.1.** 上三角乘法的对角元分别是两因子对应对角元的积，加法亦逐坐标进行。单位矩阵映到 $(1,1)$，且每个有序对均为某对角矩阵的像。核为两对角元均为零的上三角矩阵，由第一同构定理，商环同构于 $k\times k$。

</div>

<div data-mb-solution="rings-crt-three-answer" data-mb-for="rings-crt-three">

**解答 5.2.** 可取三个系数 $15,10,6$，分别在对应坐标模 $2,3,5$ 取 $1$，其余坐标为零。于是 $15+20+18=53$，得到 $[23]_{30}$。CRT 及 $(2)\cap(3)\cap(5)=(30)$ 保证剩余类唯一。

</div>

<div data-mb-solution="rings-prime-quotient-answer" data-mb-for="rings-prime-quotient">

**解答 5.3.** 因为 $2\cdot3\in(6)$ 而 $2,3$ 均不属于该理想，$(6)$ 不素。极大理想一定素，故它也不极大；也可用 $(6)\subsetneq(2)\subsetneq\mathbb Z$ 直接验证。

</div>

## 第六章

<div data-mb-solution="factor-polynomial-gcd-answer" data-mb-for="factor-polynomial-gcd">

**解答 6.1.** 直接计算得 $(t^3-1)-t(t^2-1)=t-1$。两多项式都被 $t-1$ 整除，任何公因子必整除该线性组合，故最大公因子为 $t-1$。

</div>

<div data-mb-solution="factor-shift-eisenstein-answer" data-mb-for="factor-shift-eisenstein">

**解答 6.2.** 映射 $\mathbb Q[t]\to\mathbb Q[t]$，$h(t)\mapsto h(t+1)$ 为环自同构，其逆为 $h(t)\mapsto h(t-1)$；两映射均保持单位元与乘法，因而保持不可约性。将给定多项式平移，展开得到 $t^4+5t^3+10t^2+10t+5$。该式为正次数首一（故本原）整数多项式，首项系数不被5整除，其余各系数均被5整除，常数项5不被25整除；由 $p=5$ 的 Eisenstein 判据，该式在 $\mathbb Q[t]$ 中不可约。由自同构的逆映射知原多项式亦不可约。

</div>

<div data-mb-solution="factor-content-scaling-answer" data-mb-for="factor-content-scaling">

**解答 6.3.** 写 $u=a/b$ 且整数 $a,b$ 互素，$bf=ag$。若某素数整除 $b$，则整除 $g$ 的所有系数，矛盾，故 $b$ 为单位。若某素数整除 $a$，则整除 $f$ 的所有系数，同样矛盾。故 $a,b$ 都是单位。

</div>

## 第七章

<div data-mb-solution="field-quadratic-inverse-answer" data-mb-for="field-quadratic-inverse">

**解答 7.1.** $(3+2\sqrt2)(3-2\sqrt2)=9-8=1$，故所求逆为 $3-2\sqrt2$。一般地，$(a+b\sqrt2)(a-b\sqrt2)=a^2-2b^2$。若该有理数为零，则当 $b\ne0$ 时 $a/b$ 的平方为2，与 $\sqrt2\notin\mathbb Q$ 矛盾；当 $b=0$ 时则 $a=0$。所以对于非零元素，分母非零，逆元为 $(a-b\sqrt2)/(a^2-2b^2)\in\mathbb Q(\sqrt2)$。

</div>

<div data-mb-solution="field-present-four-answer" data-mb-for="field-present-four">

**解答 7.2.** 在 $\mathbb F_2$ 上，$t^2+t+1$ 在0和1处的值均为1，故作为二次多项式不可约。于是 $\mathbb F_4=\mathbb F_2[t]/(t^2+t+1)$ 为域，记 $a=[t]$，由唯一低次代表元知恰有 $0,1,a,a+1$ 四个元素。关系 $a^2+a+1=0$ 给出 $a^2=a+1$，且 $(a+1)^2=a^2+1=a$。故 Frobenius $x\mapsto x^2$ 固定 $0,1$，交换 $a,a+1$，阶为2。

</div>

<div data-mb-solution="field-extension-degree-answer" data-mb-for="field-extension-degree">

**解答 7.3.** 令 $\alpha=\sqrt[3]2$。$t^3-2$ 由第6章的 Eisenstein 判据（素数2）不可约，故 $[\mathbb Q(\alpha):\mathbb Q]=3$，一组基按次序取 $1,\alpha,\alpha^2$。由 $\alpha^3=2$ 得 $\alpha^{-1}=\alpha^2/2$，所以逆元相对于此基的坐标为 $(0,0,1/2)$。

</div>

## 第八章

<div data-mb-solution="galois-finite-field-answer" data-mb-for="galois-finite-field">

**解答 8.1.** 设 $p$ 为素数、$r\ge1$。$\mathbb F_{p^r}$ 是 $t^{p^r}-t$ 在 $\mathbb F_p$ 上的可分分裂域，故 Galois 群阶为 $r$。Frobenius $\mathrm{Fr}(x)=x^p$ 固定 $\mathbb F_p$ 且阶为 $r$，故 $\operatorname{Gal}(\mathbb F_{p^r}/\mathbb F_p)=\langle\mathrm{Fr}\rangle\cong C_r$。对每个正因子 $d\mid r$，唯一指数为 $d$ 的子群为 $\langle\mathrm{Fr}^{\,d}\rangle$，对应固定域次数为 $d$，因而含 $p^d$ 个元素，且恰为 $\{x\in\mathbb F_{p^r}:x^{p^d}=x\}$。Galois 对应保证由此得到全部子域（任意子域均含素子域），且每个 $d$ 只对应一个子域。子域之间的包含关系对应这些正因子的整除关系。

</div>

<div data-mb-solution="galois-primitive-example-answer" data-mb-for="galois-primitive-example">

**解答 8.2.** 令 $s=\sqrt2+\sqrt3$。有 $s^{-1}=\sqrt3-\sqrt2$，故 $(s-s^{-1})/2=\sqrt2$、$(s+s^{-1})/2=\sqrt3$。于是两域相同且次数为四。$s^2=5+2\sqrt6$，即 $(s^2-5)^2=24$ 得 $s^4-10s^2+1=0$。该首一多项式的次数为四，所以就是最小多项式。

</div>

<div data-mb-solution="galois-nonnormal-cubic-answer" data-mb-for="galois-nonnormal-cubic">

**解答 8.3.** 令 $\alpha=\sqrt[3]2$ 为实根。多项式 $t^3-2$ 另两个根为 $\alpha\omega$、$\alpha\omega^2$，其中 $\omega$ 为非实三次单位根。由于 $\mathbb Q(\alpha)\subseteq\mathbb R$，另两个根不在该域，故它不是分裂域。任何固定 $\mathbb Q$ 的域自同构均将 $\alpha$ 映至同一域中其最小多项式的根，而唯一这样的根为 $\alpha$，所以自同构固定整个生成域，必为恒等映射。故自同构群为平凡群。

</div>

<div data-mb-solution="galois-inseparable-no-primitive-answer" data-mb-for="galois-inseparable-no-primitive">

**解答 8.4.** 因 $s,t$ 各自满足次数 $p$ 的方程，$[L:K]\le p^2$。考虑 $s^it^j$，其中 $0\le i,j<p$。若它们在 $K$ 上有线性关系，通分并清除非零分母后，每个系数可写为 $s^p,t^p$ 的多项式。展开等式，各项中的 $s,t$ 指数模 $p$ 分别为 $i,j$，所以不同的 $(i,j)$ 对应互不相同的单项式指数类别。由 $s,t$ 代数独立，各系数多项式均为零。这给出 $p^2$ 个线性无关元，故次数为 $p^2$。对任意有理函数 $z(s,t)$ 取 $p$ 次幂，将分子分母逐项取幂后只含 $s^p,t^p$，所以 $z^p\in K$。于是 $z$ 在 $K$ 上满足次数 $p$ 的方程，因而不能生成次数 $p^2$ 的扩张。

</div>

## 第九章

<div data-mb-solution="module-free-cyclic-answer" data-mb-for="module-free-cyclic">

**解答 9.1.** 所求群为 $\mathbb Z^2/\langle 2e_1,e_1+e_2\rangle$。在此商中第二条关系给出 $e_2=-e_1$（等式指二者的剩余类），故该群由 $e_1$ 生成且其阶整除2。将 $e_1,e_2$ 均映至 $[1]\in\mathbb Z/2$，两关系均映至零，因此诱导满同态至 $\mathbb Z/2$。源群至多有2个元素，且满射到2元群，故该同态是同构，所求群为 $\mathbb Z/2$。

</div>

<div data-mb-solution="module-infinite-sums-answer" data-mb-for="module-infinite-sums">

**解答 9.2.** 每个直和元素只有有限个非零坐标，故坐标有限和良定义且保持加法。积中的常值 $1$ 序列有无限个非零坐标，其有限部分和趋于无穷，因而不满足该有限支撑公式的适用条件。

</div>

<div data-mb-solution="module-split-example-answer" data-mb-for="module-split-example">

**解答 9.3.** 定义 $i:K\to K\oplus N,\ k\mapsto(k,0)$ 与 $p:K\oplus N\to N,\ (k,n)\mapsto n$。第一映射单射，第二映射满射，且 $\ker p=\{(k,0):k\in K\}=\operatorname{im}i$，所以是短正合列。定义同态 $s:N\to K\oplus N,\ n\mapsto(0,n)$，则 $ps=1_N$，故由分裂判据此列分裂。

</div>

## 第十章

<div data-mb-solution="smith-integer-matrix-answer" data-mb-for="smith-integer-matrix">

**解答 10.1.** 全部矩阵元素的最大公因子为 $2$，行列式等于 $12$，故两个非零 Smith 因子为 $2,6$。余核为 $\mathbb Z/2\oplus\mathbb Z/6$。

</div>

<div data-mb-solution="smith-cyclic-pair-answer" data-mb-for="smith-cyclic-pair">

**解答 10.2.** 取对角矩阵 $\operatorname{diag}(18,30)$ 作为呈示矩阵。一阶子式生成 $(6)$，二阶子式生成 $(540)$，所以 Smith 因子为 $6,90$，故所求同构类型为 $\mathbb Z/6\oplus\mathbb Z/90$。

</div>

<div data-mb-solution="smith-single-relation-answer" data-mb-for="smith-single-relation">

**解答 10.3.** 呈示矩阵为单列矩阵，所有一阶子式的最大公因子为 $2$，故唯一非零 Smith 因子为 $2$。余核为 $\mathbb Z^2\oplus\mathbb Z/2$。

</div>

## 第十一章

<div data-mb-solution="tensor-quotient-ideal-answer" data-mb-for="tensor-quotient-ideal">

**解答 11.1.** 令 $IN$ 为由 $in$（$i\in I,n\in N$）生成的子模。映射 $([r],n)\mapsto[rn]\in N/IN$ 良定义且双线性：改变 $r$ 的代表元仅使 $rn$ 改变一个 $IN$ 中的元素。故由张量泛性质诱导线性同态 $\Phi:(R/I)\otimes_R N\to N/IN$。反向由 $n\mapsto[1]\otimes n$ 得线性映射，它在每个生成元 $in$ 上为零，因为 $[1]\otimes in=[i]\otimes n=0$，因此在 $IN$ 上为零，诱导 $\Psi:N/IN\to(R/I)\otimes_R N$。有 $\Phi\Psi([n])=[n]$，且 $\Psi\Phi([r]\otimes n)=[1]\otimes rn=[r]\otimes n$。剩余类及纯张量分别生成两端，故两映射互逆，所求同构成立。

</div>

<div data-mb-solution="tensor-integer-computation-answer" data-mb-for="tensor-integer-computation">

**解答 11.2.** 分别由最大公因子公式得到 $\mathbb Z/6$ 和零群。第二个张量积同构于 $\mathbb Z/1$。

</div>

<div data-mb-solution="tensor-torsion-rationals-answer" data-mb-for="tensor-torsion-rationals">

**解答 11.3.** 对每个 $a\in A$ 选取正整数 $n$ 使 $na=0$。任意有理数 $q$ 可表示为 $n(q/n)$，所以 $a\otimes q=(na)\otimes(q/n)=0$。纯张量生成全部张量积。

</div>

## 第十二章

<div data-mb-solution="projectives-split-surjection-answer" data-mb-for="projectives-split-surjection">

**解答 12.1.** 由投射性，将 $1_P$ 沿 $p$ 提升得同态截面 $s:P\to B$，满足 $ps=1_P$。任取 $b\in B$，有 $b=(b-s(p(b)))+s(p(b))$，第一项属于 $\ker p$。若 $u+s(v)=0$（$u\in\ker p,v\in P$），施行 $p$ 得 $v=0$，所以 $u=0$。因此线性映射 $\ker p\oplus P\to B,\ (u,v)\mapsto u+s(v)$ 双射，其逆为 $b\mapsto(b-s(p(b)),p(b))$，故为所求同构。

</div>

<div data-mb-solution="injective-integers-not-answer" data-mb-for="injective-integers-not">

**解答 12.2.** 考虑 $2\mathbb Z\to\mathbb Z$ 将 $2$ 映至 $1$ 的同态。若延拓至 $\mathbb Z$，$1$ 的像 $a$ 必满足 $2a=1$，无整数解。

</div>

<div data-mb-solution="flat-direct-sum-answer" data-mb-for="flat-direct-sum">

**解答 12.3.** 设 $(F_i)_{i\in S}$ 为一族平坦左 $R$-模，$f:A\to B$ 为右模单同态。由一般环上张量与左模直和的自然相容性，$f\otimes1_{\bigoplus_i F_i}$ 在两端的自然同构下对应 $\bigoplus_i(f\otimes1_{F_i}):\bigoplus_i(A\otimes_R F_i)\to\bigoplus_i(B\otimes_R F_i)$。每个分量映射由平坦性为单射，故若有限支撑向量的像为零，则各分量向量均为零。因此所得直和映射为单射，证明 $\bigoplus_iF_i$ 平坦；空直和为零模也成立。

</div>

## 第十三章

<div data-mb-solution="localization-zero-examples-answer" data-mb-for="localization-zero-examples">

**解答 13.1.** 令 $S=\mathbb Z\setminus\{0\}$，则 $S^{-1}\mathbb Z=\mathbb Q$。每个 $\mathbb Z/n$ 的元素均被 $n\in S$ 零化，故 $S^{-1}(\mathbb Z/n)=0$；由局部化与张量的同构，$\mathbb Q\otimes_{\mathbb Z}(\mathbb Z/n)=0$（包括 $n=1$）。再取 $S_2=\{2^j:j\ge0\}$。模3约化 $\mathbb Z/6\to\mathbb Z/3$ 中，$2$ 在目标上作用可逆，故诱导同态 $S_2^{-1}(\mathbb Z/6)\to\mathbb Z/3,\ [a]/2^j\mapsto[a]_3[2]_3^{-j}$。它满射（分母取1）。若某分式像为零，则 $3\mid a$，此时 $2[a]=0$ 于 $\mathbb Z/6$，故原分式为零。所得同态为同构，因此只使2可逆时局部化结果为 $\mathbb Z/3$。

</div>

<div data-mb-solution="localization-local-int-answer" data-mb-for="localization-local-int">

**解答 13.2.** $\mathbb Z_{(p)}=\{a/s\in\mathbb Q:a,s\in\mathbb Z,\ p\nmid s\}$。若 $p\nmid a$，则分式逆元 $s/a$ 仍属于该环，所以为单位。若 $p\mid a$，则 $a/s$ 属于理想 $p\mathbb Z_{(p)}$。映射 $a/s\mapsto[a]_p[s]_p^{-1}$ 为到域 $\mathbb F_p$ 的含幺满同态（交叉相乘验证良定义，分母非零），其核恰为 $p\mathbb Z_{(p)}$，故该理想为极大理想，且其中不含单位。反之其他元素均为单位，因此它是唯一极大理想，并精确给出全体单位及非单位。

</div>

<div data-mb-solution="localization-scalar-to-field-answer" data-mb-for="localization-scalar-to-field">

**解答 13.3.** 标量同态 $k[t]\to k$ 由 $t\mapsto0$ 定义。对呈示 $R\xrightarrow{\times t^2}R\to R/(t^2)\to0$ 与 $k$ 张量，由右正合性及 $k\otimes_R R\cong k$，所得余核为 $k\xrightarrow{0}k$ 的余核，即 $k$。同理，第二个呈示的关系系数 $t-1$ 映至 $-1$，故换底后的关系映射为乘 $-1$ 的同构，余核为零，得到 $k\otimes_RR/(t-1)=0$。

</div>

## 第十四章

<div data-mb-solution="noetherian-ideal-chain-answer" data-mb-for="noetherian-ideal-chain">

**解答 14.1.** 商环的任意递增理想链，取原像得到原环的递增理想链。后者稳定，取像恢复各商理想，故前者稳定。

</div>

<div data-mb-solution="nakayama-local-generators-answer" data-mb-for="nakayama-local-generators">

**解答 14.2.** 由局部化的素理想对应，$R=k[t]_{(t)}$ 的唯一极大理想为 $tR$。因为 $x$ 的剩余类生成 $M/tM$，有 $M=Rx+tM$。于是有限生成商模 $M/Rx$ 满足 $M/Rx=t(M/Rx)$。由 Nakayama 引理，$M/Rx=0$，所以 $M=Rx$，即 $x$ 生成 $M$。

</div>

<div data-mb-solution="completion-intersection-power-answer" data-mb-for="completion-intersection-power">

**解答 14.3.** 因 $R=k[t]$ 是 PID，理想 $(t^2)$ 与 $(t^n)$ 的交恰由二者共同倍数生成，故 $N\cap I^nM=(t^{\max(n,2)})$（$n=0$ 时也成立，约定 $I^0=R$）。取 $c=2$，对任意 $n\ge2$，有 $I^{n-2}(N\cap I^2M)=(t^{n-2})(t^2)=(t^n)=N\cap I^nM$。故 $c=2$ 满足 Artin–Rees 等式。

</div>

<div data-mb-solution="completion-local-polynomial-fidelity-answer" data-mb-for="completion-local-polynomial-fidelity">

**解答 14.4.** 令 $A=k[y]_{(y)}$。对 $n\ge1$，自然映射 $k[x,y]\to A[x]/(x^n)$ 使每个 $f\notin(x,y)$ 映为单位：其关于 $x$ 的常数项 $f(0,y)$ 在 $A$ 中为单位，其余项被 $x$ 整除，故提取常数项后用有限几何级数可逆转 $1$ 加幂零元的形式。由局部化泛性质，诱导 $R/(x^n)\to A[x]/(x^n)$。反向，因为 $k[y]\setminus(y)$ 的元素都不在 $(x,y)$ 中，故在 $R$ 中为单位，可定义 $A[x]/(x^n)\to R/(x^n)$。两复合在原多项式、分母逆元及 $x$ 上为恒等，且构造与模 $x^n$ 过渡相容，故逐层是自然同构。取逆极限得 $\widehat R=A[[x]]$。由于 $(x)R\subseteq(x,y)R$（唯一极大理想），Noether 局部环的完备化判据给出 $R\to A[[x]]$ 忠实平坦。若 $R_0=k[x,y]$，则其 $(x)$-进完备环为 $k[y][[x]]$。取非零模 $M=R_0/(x-1)\cong k[y]$，$x$ 在其上作用为恒等，所以 $x^nM=M$ 对每个 $n\ge1$ 成立，完备化为零。由有限生成模的完备化与张量自然同构，$\widehat R_0\otimes_{R_0}M=0$，给出不忠实平坦的反例。

</div>

## 第十五章

<div data-mb-solution="representations-order-two-answer" data-mb-for="representations-order-two">

**解答 15.1.** 设生成元在表示空间 $V$ 上的线性作用为 $T$，则 $T^2=1$。因 $\operatorname{char}k\ne2$，定义 $P_+=(1+T)/2$ 与 $P_-=(1-T)/2$，分别满足 $P_\pm^2=P_\pm$、$P_+P_-=P_-P_+=0$ 及 $P_++P_-=1$。由 $TP_\pm=\pm P_\pm$ 知像包含于相应特征子空间；反之若 $Tv=\pm v$，则 $P_\pm(v)=v$，故两像恰为相应特征子空间。任意 $v=P_+(v)+P_-(v)$，交为零（可用互相正交的投影，或由 $2v=0$ 推出），故 $V=\ker(T-1)\oplus\ker(T+1)$。

</div>

<div data-mb-solution="representations-modular-coinvariants-answer" data-mb-for="representations-modular-coinvariants">

**解答 15.2.** 由群代数的截断多项式同构，$V=k[u]/(u^p)$，$g=1+u$，因此固定 $g$ 等价于被 $u$ 零化。对 $v=\sum_{j=0}^{p-1}a_j u^j$，乘 $u$ 为零当且仅当 $a_0=\cdots=a_{p-2}=0$，故 $V^G=ku^{p-1}$。余不变量关系由 $g^jv-v$ 生成；$g-1=u$，而其他 $g^j-1$ 皆为 $u$ 的倍数，因而关系子空间恰为 $uV$，故 $V_G=V/uV\cong k$。因 $p\ge2$，$u^{p-1}\in uV$，故自然映射 $V^G\to V_G$ 在一维不变量上恒为零。

</div>

<div data-mb-solution="representations-tensor-characters-answer" data-mb-for="representations-tensor-characters">

**解答 15.3.** 选非零基向量 $v,w$，则 $v\otimes w$ 为张量积的一组基，$g(v\otimes w)=\chi(g)v\otimes\psi(g)w=\chi(g)\psi(g)(v\otimes w)$，故张量上的标量为两者之积。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**练习 16.1 解答。** 由二面体关系，$[s,r]=srs^{-1}r^{-1}=r^{-2}$，所以 $\langle r^2\rangle\subseteq D_{2m}'$。$\langle r^2\rangle$ 在 $r$ 的共轭下不变、在 $s$ 的共轭下取逆，故正规。在其商中 $r^2=1$，所以 $srs^{-1}=r^{-1}=r$，商的两个生成元交换，从而商交换。由 $G'$ 的最小性知反向包含亦成立。$m=2$ 时 $\langle r^2\rangle=1$，原群非平凡交换，长度为 $1$；$m>2$ 时 $\langle r^2\rangle$ 非平凡循环，第二派生子群为 $1$，长度为 $2$。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**练习 16.2 解答。** 直积群的交换子由坐标分别计算：
$$
[(g,h),(g',h')]=([g,g'],[h,h']),
$$
所以生成子群包含于 $G'\times H'$。将第二坐标同时取为 $1$，得到所生成的 $G'\times\{1\}$；第一坐标同时取成 $1$，可生成 $\{1\}\times H'$。二者的乘积给反向包含。迭代应用这一等式，可得任意层的派生子群逐坐标计算。故其派生列依次为 $S_3\times S_4,\ A_3\times A_4,\ 1\times V,\ 1$，$V$ 为双对换子群，长度 $3$。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**练习 16.3 解答。** 若 $G$ 可解，反序排列由 $G$ 到 $1$ 的派生列，每一项为后一项的派生子群、正规且商交换，于是得到所需子群链。反之由 $H_0=1$ 开始归纳：$H_{i-1}$ 在 $H_i$ 正规，商 $H_i/H_{i-1}$ 交换，派生长度至多 $1$。命题 16.1 说明若 $H_{i-1}$ 的派生长度至多 $i-1$，则 $H_i$ 的长度至多 $i$。所以 $G=H_k$ 的长度至多 $k$，上述证明不要求 $H_i$ 在 $G$ 中正规。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**练习 16.4 解答。** 由于 $A_4$ 在 $S_4$ 正规，每个所给交换子都在 $A_4$。反之，任取三循环 $h=(a\,b\,c)$，令 $g=(a\,b)$，则 $ghg^{-1}=(b\,a\,c)=h^{-1}$。所以 $[g,h]=h^{-2}=h$，因 $h$ 的阶为 $3$。所有三循环都在这个交换子生成子群中，故它是 $A_4$。而正文已算出 $[A_4,A_4]=V$，该子群阶为四，不含三循环。区别是前者允许 $g$ 是奇置换，后者要求两项均属 $A_4$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**练习 16.5 解答。** 在 $S_4$ 的派生列中，$A_4$ 经两次派生子群运算达到 $1$，而 $S_4/A_4\simeq C_2$ 经一次运算达到平凡群，所以 $s+t=2+1=3$，等于 $S_4$ 的长度。对 $S_3\times C_2$，正规子群 $S_3\times\{1\}$ 长度仍为 $2$，商 $C_2$ 长度 $1$，但直积的派生列为 $S_3\times C_2>A_3\times\{1\}>1$，长度 $2<3$。长度上界并非总能取到：核与商的派生过程未必需要相继进行。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**练习 17.1 解答。** 由练习16.1得 $\gamma_2=\langle r^2\rangle$。对 $r^k$，任一旋转与它的交换子为1，任一反射 $r^\ell s$ 作第一因子与它的交换子为 $r^{-2k}$，因为该反射将 $r^k$ 共轭为 $r^{-k}$。因此 $[D_{16},\langle r^2\rangle]=\langle r^4\rangle$，再取交换子得平凡群。下中心列为 $\gamma_1=D_{16},\gamma_2=\langle r^2\rangle,\gamma_3=\langle r^4\rangle,\gamma_4=1$。一个旋转 $r^k$ 属于中心恰当 $r^{2k}=1$（与反射交换的条件）；任何反射均不属于中心，因为其共轭 $r$ 为 $r^{-1}\ne r$。故 $Z_0=1$、$Z_1=\langle r^4\rangle$。商 $D_{16}/Z_1$ 的旋转像阶4、反射像阶2且仍为取逆作用，两个不同的旋转陪集各含4元，因此是对应的8阶二面体群；其中心由 $r^2$ 的像生成，故 $Z_2=\langle r^2\rangle$。再取商，旋转像阶2，取逆作用平凡，故该商为交换群，从而 $Z_3=D_{16}$。上下中心列均证明幂零类为3。另一方面第一派生子群 $\langle r^2\rangle$ 是非平凡循环群，其派生子群为1，故派生长度为2。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**练习 17.2 解答。** 设 $x=(a,b,c)$、$y=(u,v,w)$。由 $yxy^{-1}=[y,x]x$ 及 (17.3)，有 $[y,x]=(0,0,ub-av)$，故 $yxy^{-1}=(a,b,c+ub-av)$。若 $(a,b)=(0,0)$，则每个共轭像均等于 $x$，共有 $p$ 个中心元素，各给出一个大小1的共轭类。若 $(a,b)\ne(0,0)$，则线性映射 $(u,v)\mapsto ub-av$ 从 $\mathbb F_p^2$ 到 $\mathbb F_p$ 非零，因而满射。于是该共轭类恰为 $\{(a,b,d):d\in\mathbb F_p\}$，大小为 $p$。共有 $p^2-1$ 个非零二元组 $(a,b)$，每个对应一个这类共轭类，故全部类数为 $p+(p^2-1)=p^2+p-1$，可能的大小恰为1与 $p$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**练习 17.3 解答。** 若 $xZ(G)$ 生成 $G/Z(G)$，任意 $g,h$ 可写成 $g=x^az$、$h=x^bw$，其中 $z,w$ 在中心。两种次序的乘积均为 $x^{a+b}zw$，所以 $g,h$ 交换。若 $|G|=p^2$，类方程给 $|Z(G)|\ge p$，所以 $G/Z(G)$ 阶为 $1$ 或 $p$。这两个阶的群都是循环群（在素数阶情形，非单位元的阶按 Lagrange 定理只能等于 $p$），应用上述结论即知 $G$ 交换。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**练习 17.4 解答。** 定理 17.2 给出 $P$ 幂零，引理 17.3 说明 $N_P(H)>H$。由 $H$ 的极大性得 $N_P(H)=P$，故 $H\triangleleft P$。商 $P/H$ 非平凡，且若它有一个非平凡真子群，其原像严格位于 $H$ 与 $P$ 之间，矛盾。取商中任意非单位元 $x$，其阶按 Lagrange 定理为 $p^d$（$d\ge1$）；$x^{p^{d-1}}$ 生成一个阶 $p$ 的子群。它不能是非平凡真子群，所以整个商的阶就是 $p$。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**练习 17.5 解答。** 对每个 $j$，逐坐标计算交换子给 $\gamma_j(G\times H)=\gamma_j(G)\times\gamma_j(H)$，反向包含由另一坐标取单位元得，递推成立。这样的直积等于 $1$ 当且仅当两因子当层都等于 $1$，所以最小终止次数所对应的幂零类为两类的最大值。$D_{16}$ 类为 $3$、$U_3(\mathbb F_3)$ 类为 $2$，所以直积类为 $3$。第二层是 $\langle r^2\rangle\times Z(U_3(\mathbb F_3))\simeq C_4\times C_3$，第三层是 $\langle r^4\rangle\times1\simeq C_2\times1$。故相应因子同构于 $C_2\times C_3\simeq C_6$，其中最后同构由两个循环因子的阶互素得到。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**练习 18.1。** 令 $r$ 为三阶旋转元、$t$ 为一个反射元，满足 $trt^{-1}=r^{-1}$ 和 $t^2=1$。商的非单位元 $\bar t$ 因此作用为 $a\mapsto-a$（以 $r^a$ 标记核元素）。取 $s(1)=1$、$s(\bar t)=t$，因为 $t^2=1$，截面保持乘法，所有因子集项为零。但该作用并非恒等作用：在 $C_3$ 中 $r^{-1}\ne r$，所以这份扩张是半直积而非核、商的直积。其中间群亦非交换群，与交换直积 $C_3\times C_2$ 不同构。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**练习 18.2 解答。** 令 $x$ 生成 $C_4$，将 $A=C_2$ 的非零元识别为 $x^2$，$Q=C_2$ 采用加法记号。取 $s(\bar0)=1,s(\bar1)=x$，则因归一化 $f(\bar0,\bar0)=f(\bar0,\bar1)=f(\bar1,\bar0)=0$；而 $s(\bar1)^2=x^2$ 且 $s(\bar0)=1$，故 $f(\bar1,\bar1)=\bar1\in A$。中间群交换，故作用平凡。对任意归一化 $c:Q\to A$，$c(\bar0)=0$，有 $(\delta c)(\bar1,\bar1)=2c(\bar1)-c(\bar0)=0$（系数群阶2），其他三项由归一化亦为零。这穷尽截面的两种选择，即 $x$ 或 $x^3$ 的提升，均无法将因子集化为零，故扩张不分裂。对 Klein 四元群 $C_2\times C_2$，取第一坐标为核、第二坐标为商，第二因子的包含给出同态截面，四个因子集表项均为零，故扩张分裂。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**练习 18.3。** $D_8$ 中旋转 $r$ 与反射 $t$ 满足 $trt^{-1}=r^{-1}$；$Q_8$ 中 $jij^{-1}=-i=i^{-1}$。以指数标记核，非平凡商元的作用在二者均为 $a\mapsto-a$。二面体群里 $t^2=1$，归一化表的非平凡项为零，扩张分裂。四元数群里 $j^2=-1=i^2$，该因子集的表项为核中对应指数二的元素。更换截面只会给这一项增加 $a+(-a)=0$，所以它始终非零，扩张不分裂。等价地，$i^a j$ 的平方始终为 $-1$，非单位商元不存在二阶提升元。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**练习 18.4。** 原截面是同态，原来的因子集为零。作用平凡，式（18.4）给 $f'(p,q)=c(p)+c(q)-c(p+q)$，商群的指标按模三运算。因此
$$
f'(\bar1,\bar1)=3,\quad
f'(\bar1,\bar2)=f'(\bar2,\bar1)=0,\quad
f'(\bar2,\bar2)=-3.
$$
输入有一项为零时仍归一化为零。此非零因子集由直积中更换截面所致；用 $-c$ 再次变换即可将全部表项化为零。分裂性取决于是否存在因子集为零的截面，而非当前截面是否为同态。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**练习 18.5。** 以 $(a,i)$ 记半直积元素，则 $(a,1)^2=(a-a,0)=(0,0)$，而 $(a,1)$ 不在核中。因此 $\{(0,0),(a,1)\}$ 都是补子群。反过来二阶补子群的唯一非单位元必映至商群的非单位元，所以均为上述形式。核内共轭满足
$$
(b,0)(a,1)(-b,0)=(a+2b,1).
$$
所以核内共轭类由 $C_n/2C_n$ 参数化。若 $n$ 奇，乘以二是双射，只有一类；若 $n$ 偶，乘二的像是由偶整数类构成的子群，恰有两类。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 解答。** 平凡作用下 $A^\alpha/N_\alpha(A)=\mathbb Z/5\mathbb Z$，故恰有5个扩张类。令整数坐标 $y$ 为核生成元、$x$ 为商生成元的提升。对于 $c=0,1,2,3,4$，中间群由相互交换的 $y,x$ 及关系 $5x=cy$ 呈示：由式（19.1），每个元素唯一写为 $ay+ix$（$a\in\mathbb Z,0\le i<5$），所以无其他关系。由 Bézout 可逆整数基变换，关系向量 $(-c,5)$ 的 Smith 非零因子为 $\gcd(c,5)$，故中间群为 $\mathbb Z\oplus C_{\gcd(c,5)}$。$c=0$ 时为分裂扩张 $\mathbb Z\oplus C_5$；$c=1,2,3,4$ 时 $\gcd(c,5)=1$，中间群均同构于 $\mathbb Z$，但均不分裂。后四种扩张两两不等价，因为由定理19.2，不同模5剩余类对应不同的保持核商识别的扩张类。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2。** $A/6A$ 的阶为 $\gcd(8,6)=2$，可选代表元 $c=0,1$。零类分裂，关系矩阵的 $d=\gcd(8,6,0)=2$，所以Smith 因子为 $2,24$，中间群 $C_2\times C_{24}$。$c=1$ 类不分裂，$d=\gcd(8,6,1)=1$，因子为 $1,48$，中间群 $C_{48}$。中间群都交换并不保证扩张分裂。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 解答。** 作用取逆，$N_\alpha=0$，$A^\alpha=\{0,4\}$，故两类由 $c=0,4$ 表示。由命题19.1，不论如何更换提升，其平方的核坐标恒为该 $c$。零类中，全部八个核外元素恰为商生成元的提升，均非单位元而平方为单位元，故其阶全为2。非零类中，所有核外元素的平方为 $\iota(4)$，此元素非平凡且阶为2，故每个核外元素的阶恰为4。核 $C_8$ 本身有唯一的阶2元素（即 $\iota(4)$）。因此第一个群共有 $8+1=9$ 个阶2元素，第二个群恰有1个。元素的阶及其个数是抽象群的同构不变量，故这两个阶16的中间群不可能同构。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 解答。** 在 $C_8$ 的加法坐标下，乘3为自同构（3与8互素），且 $3^2\equiv1\pmod8$，故定义 $C_2$ 的作用。固定子群由 $3a=a$ 确定，即 $2a=0$，故 $A^\alpha=\{0,4\}$。范数 $N_\alpha(a)=a+3a=4a$ 的像恰为 $\{0,4\}$，所以 $A^\alpha/N_\alpha(A)$ 为零群，只有一个扩张类且分裂。若给定提升满足 $x^2=\iota(4)$，取 $x'=\iota(1)x$，由命题19.1有 $(x')^2=\iota(4+N_\alpha(1))=\iota(4+4)=\iota(0)=1$。其商像仍为非单位元，因此 $x'$ 恰为二阶元素，作为截面生成元即可。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5。** $T^r=0$ 且 $r\le p$，故在特征 $p$ 有 $(I+T)^p=I+T^p=I$。固定点群是 $\ker T=\mathbb F_p e_1$。在 $\mathbb F_p[z]$ 有
$$
1+z+\cdots+z^{p-1}=(z-1)^{p-1},
$$
因 $\mathbb F_p[z]$ 为整环，两边乘以 $z-1$ 都等于 $z^p-1=(z-1)^p$，故上述多项式恒等式成立。代入线性算子 $\alpha=I+T$，得到 $N_\alpha=\sum_{j=0}^{p-1}\alpha^j=T^{p-1}$。若 $1\le r<p$，则 $T^{p-1}=0$，故范数像平凡而固定子群为 $\mathbb F_p e_1$，商恰为一维空间，有 $p$ 个扩张类，其中仅零类分裂。若 $r=p$，则 $T^{p-1}$ 将 $e_p$ 映至 $e_1$，其余基向量映至零，所以范数像恰为 $\mathbb F_p e_1=A^\alpha$，商为零群，只有一个扩张类且分裂。此结论包括 $p=2$ 及其相应的边界 $r=1,2$。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**解 20.1。** 群交换，故交换子子群平凡，$\Phi(P)=pP\simeq C_{p^{a-1}}\times C_{p^{b-1}}$（$C_1$ 为平凡群）。商为 $\mathbb F_p^2$，最少生成元数为二。$p=3,a=2,b=1$ 时 $|P|=27$、$|\Phi(P)|=3$，式（20.1）给 $3^2(3^2-1)(3^2-3)=432$ 个有序生成对，全部有序对的个数 $27^2=729$，成功率 $432/729=16/27$。取样允许重复，但重复的有序对不生成原群。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**解 20.2。** $D_8$ 的元素是 $r^i,r^is$，其中 $0\le i<4$。$r^i$ 的平方在 $\langle r^2\rangle$ 内，$r^is$ 的平方为单位元，故 $D_8^2=\langle r^2\rangle$。模 $\langle r^2\rangle$ 后 $r,s$ 都是相互交换的二阶元，且 $[r,s]=r^2$，所以交换子子群亦是 $\langle r^2\rangle$，由定理 20.1 得 $\Phi(D_8)=\langle r^2\rangle$。商是二维 $\mathbb F_2$ 空间，三条直线的原像为 $\langle r\rangle$、$\langle r^2,s\rangle$、$\langle r^2,rs\rangle$。有序生成对共 $2^2(4-1)(4-2)=24$ 个。$s,r^2s$ 在商中的像相同，仅张成一维子空间，不能生成。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**解 20.3。** 利用第十七章的乘法，归纳得
$$
(a,b,c)^n=(na,nb,nc+\tbinom n2 ab)\qquad(n\ge1).
$$
归纳步骤的交叉增量是 $nab$，且 $\binom{n+1}2=\binom n2+n$。若 $p$ 奇，$\binom p2$ 被 $p$ 整除，因此 $p$ 次幂均为单位元；若 $p=2$，平方为 $(0,0,ab)$，部分平方非平凡但均属于中心直线。无论哪种情形，交换子按（17.3）生成整个第三坐标直线，所以 $\Phi=\{(0,0,c):c\in\mathbb F_p\}$。前两个标准坐标的提升 $(1,0,0),(0,1,0)$ 在商中构成一组基，故生成原群。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**解 20.4。** 令 $k=d+s$，$u_i=p^{i-k}$（$0\le i<d$），则 $0<u_i<1$。失败概率为 $F=1-\prod_{i=0}^{d-1}(1-u_i)$。因为乘积不超过每个因子，$F\ge\max_i u_i=p^{d-1-k}=p^{-s-1}$。另一方面，$1-(1-u)(1-v)=u+v-uv\le u+v$ 对 $u,v\in[0,1]$ 成立，逐次应用得 $F\le\sum_i u_i=p^{-s}(1-p^{-d})/(p-1)$。当 $d=1$ 时两个界均等于唯一的 $u_0$；非平凡有限 $p$-群的 $d=1$ 当且仅当其最少生成元数为1，即为非平凡循环 $p$-群。若 $d\ge2$，去掉最大 $u_i$ 对应因子后的积严格小于1且为正，故下界严格；至少两个严格正因子的 $-uv$ 项给出严格上界，后续应用不等式保持严格。因此同时取等恰在 $d=1$ 时成立，对任意 $s\ge0$ 均如此。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**解 20.5。** $S_3$ 的三个对换各生成一个阶二子群。由 Lagrange 定理，含某个这样的子群的子群阶只能是二或六，故它们都是极大真子群，其中任意两个的交都平凡。因此 $\Phi(S_3)=1$。所有平方是偶置换，三循环的平方是另一个三循环，故 $S_3^2=A_3$。符号同态使 $[S_3,S_3]\subseteq A_3$，而两个不同换位的交换子是非平凡三循环，所以 $[S_3,S_3]=A_3$，乘积仍为 $A_3$。阶六不是素数幂；阶二极大子群并不正规，定理 20.1 开头断言极大真子群为指数 $p$ 的正规子群那一步不再成立。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解 21.1。** 每个自同构将循环生成元映为原生成元的 $u$ 倍，其中 $u$ 模 $p^n$ 且不被 $p$ 整除。模 $\Phi(P)=pP$ 后作用是乘 $\bar u\in\mathbb F_p^\times$。每个非零剩余类都能提升为满足条件的 $u$，所以像即 $\mathbb F_p^\times$。核中的 $u$ 恰是模 $p^n$ 的 $1+pj$，有 $p^{n-1}$ 个，故 $\rho$ 仅在 $n=1$ 时为单射。$p=2$ 时像平凡，上述计数仍成立。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解 21.2。** 用 $e,f$ 表示阶 $p^a,p^b$ 的标准生成元。由于 $p^b f=0$，同态的一般形式为
$$
e\mapsto u e+v f,\qquad f\mapsto p^{a-b}w e+z f,
$$
其中 $u$ 模 $p^a$，$v,w,z$ 模 $p^b$。这些选择都使 $p^a e,p^b f$ 的像为零，因而给出全部同态。商基下矩阵为 $\left(\begin{smallmatrix}\bar u&0\\\bar v&\bar z\end{smallmatrix}\right)$；原同态可逆当且仅当 $\bar u,\bar z$ 非零，由 Burnside 基定理，像生成商等价于生成原群。像即全部此类下三角可逆矩阵，共 $p(p-1)^2$ 个。核要求 $u\equiv1,v\equiv0,z\equiv1\pmod p$，$w$ 任取，所以其阶为 $p^{a-1}p^{b-1}p^bp^{b-1}=p^{a+3b-3}$。乘以像的阶，得到 $|\operatorname{Aut}(P)|=p^{a+3b-2}(p-1)^2$。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解 21.3。** $D_8$ 中仅 $r,r^{-1}$ 为阶4的元素，因此任何自同构将 $r$ 映至 $r^\varepsilon$（$\varepsilon=\pm1$）。$s$ 的像必须与 $r$ 的像共同生成 $D_8$，故不能属于 $\langle r\rangle$；全部四个核外元素为 $r^js$（$0\le j<4$），均有平方为1且将 $r^\varepsilon$ 共轭取逆。于是每个赋值 $r\mapsto r^\varepsilon,\ s\mapsto r^js$ 都满足群呈示关系并生成全群，从而给出满自同态；由有限性即为自同构。参数互异时赋值不同，故恰有8个自同构。由上一章 $\Phi(D_8)=\langle r^2\rangle$，有序商基 $(\bar r,\bar s)$ 下，$\bar r$ 不变，$\bar s$ 映为 $(j\bmod2)\bar r+\bar s$。偶 $j$ 诱导恒等矩阵，奇 $j$ 诱导同一个非恒等矩阵 $\begin{pmatrix}1&1\\0&1\end{pmatrix}$。故像阶2、核阶4（核中 $\varepsilon=\pm1$ 且 $j=0,2$），严格小于 $\operatorname{GL}_2(\mathbb F_2)$ 的6个矩阵。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解 21.4。** 由（21.3），以 $(v,t)$ 共轭将 $(w,s)$ 映为 $(w,s+\omega(v,w))$。映射 $v\mapsto[w\mapsto\omega(v,w)]$ 线性，且若两个坐标基都与 $v$ 的配对为零，则 $v=0$。故该映射为从二维向量空间到二维对偶空间的单射，从而满射。定理 21.3 的核中每个线性函数都来自这样的内自同构，逆向包含亦成立。第一列非零有 $p^2-1$ 种，第二列不在其直线上有 $p^2-p$ 种，故自同构总数是 $p^2(p^2-1)(p^2-p)$。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解 21.5。** 因 $\Phi(P)$ 特征，$\alpha$ 诱导线性变换 $\bar\alpha$。若 $x\in P^\alpha=\{x:\alpha(x)=x\}$，其商像必属于固定子空间 $V^{\bar\alpha}$。反之，若商向量 $v$ 固定，则其纤维（一个 $\Phi(P)$ 的陪集）被 $\alpha$ 保持，大小为 $|\Phi(P)|=p^m$（$m\ge0$）。循环群 $\langle\alpha\rangle$ 在此集合上作用，阶为 $q^h$，各轨道大小整除它，均为 $q$ 的幂。若无单点轨道，则每个轨道大小被 $q$ 整除，故整个陪集大小也被 $q$ 整除，与 $q\ne p$ 矛盾。故纤维含一个固定提升，得到 $P^\alpha$ 在 $V$ 中的像恰为 $V^{\bar\alpha}$。这不要求固定子群到固定子空间的映射单射。例取奇素数 $p$ 及 Heisenberg 群 $P_{\mathrm H}$，由（21.4）选 $M=-I$，其行列式为1，得 $\alpha(v,t)=(-v,t)$。它为阶2的自同构，商作用 $-I$ 因 $p$ 奇只有零固定向量，而原群中 $\alpha$ 的固定元素恰为中心直线 $\{(0,t)\}$，非平凡。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

由于 $H$ 正规，对任意代表 $t_i$ 有 $t_i h t_i^{-1}\in H$，故 $Ht_i h=Ht_i$，所有循环长度均为1。于是
$$
 \operatorname{Ver}_{G,H}(h)=\prod_i\overline{t_i h t_i^{-1}}.
$$
若 $H$ 还包含于 $Z(G)$，则每个共轭都等于 $h$，故积为 $\overline h^{[G:H]}$；此时 $H$ 交换，可省略阿贝尔化记号。单有正规性不能把每个共轭都替换为原群元素。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

$(123)$ 的右陪集作用无不动点，因为那将使它的某个共轭属于二阶群 $H$。因其三次方为单位元，作用必为一个三循环，转移为相应代表元共轭的 $(123)^3=1$。对换 $u=(12)$ 属于 $H$，它在三个陪集上的循环长度均为一或二。不动的陪集恰有一个：若 $Ht$ 被固定，则 $t u t^{-1}\in H$ 且非单位元，因而 $t u t^{-1}=u$，推出 $t\in C_{S_3}(u)=H$。其项为 $u$，另一循环的长度为2、项为 $u^2=1$。故转移将三循环映至 1、将对换映至 $u$，满射到二阶群；核恰是三阶 $A_3$。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

右陪集为 $H,Ha,Ha^2$，在右乘 $a$ 下构成一个长度为三的循环。以 $H$ 为循环起点，代表元取 $1$，公式给 $\operatorname{Ver}_{G,H}(a)=a^3$，是 $H$ 的生成元。由同态性，$a^j$ 在核中当且仅当 $4\mid j$，故核为 $\langle a^4\rangle$，阶三。对于 $a^{3j}\in H$，转移给 $a^{9j}=(a^{3j})^3$，与指数 $[G:H]=3$ 的取幂一致。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

令 $B=gAg^{-1}$。由 $B\le Z(P)$，有 $P\le C_G(B)$；而由 $A\le Z(P)$ 经 $g$ 共轭得 $B\le Z(gPg^{-1})$，故 $gPg^{-1}\le C_G(B)$。因为 $P$ 是 $G$ 的 Sylow $p$-子群，这两个群在 $C_G(B)$ 中仍为 Sylow $p$-子群。由该中心化子内的 Sylow 共轭定理，存在 $c\in C_G(B)$ 使 $c(gPg^{-1})c^{-1}=P$。令 $n=cg$，则 $n\in N_G(P)$，且 $nan^{-1}=c(gag^{-1})c^{-1}=gag^{-1}$ 对每个 $a\in A$ 成立。原证明中只需 $P$ 与 $gPg^{-1}$ 都逐点中心化 $B$，不需二者各自为阿贝尔群；Sylow 条件仍用来保证在共同中心化子中的共轭性。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

对阶 $p$ 的 Sylow 子群 $P$，共轭作用给出群同态 $N_G(P)\to\operatorname{Aut}(P)$，核为 $C_G(P)$。因为 $P$ 循环且阶为素数，任一非单位元均为生成元，所以其自同构群阶为 $p-1$。诱导像的阶整除 $p-1$，并整除 $|N_G(P)|$ 进而整除 $|G|$；由 $\gcd(|G|,p-1)=1$ 知其像为平凡群。故正规化子逐点中心化 $P$，即 $P\subseteq Z(N_G(P))$，由 Burnside 正规 $p$-补定理得到阶 $[G:P]$ 的正规补。若 $|G|=75=3\cdot25$ 且 $p=3$，Sylow 3-子群阶为3，且 $\gcd(75,2)=1$，故存在（且唯一）阶25的正规3-补。

</div>

## 第二十三章

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

若 $p=2$，$P$ 为对换生成的二阶群，其正规化子即 $P$，作用平凡，故 $D=1$ 且 $P\cap[G,G]=1$。阿贝尔化的二部分为 $C_2$，也存在正规补 $A_3$。若 $p=3$，$P=A_3$ 正规。取生成元 $u=(123)$，一个换位将其映至 $u^{-1}$，相应差为 $u^{-2}=u$，所以 $D=P$。三部分平凡，由正文的等价判据知不存在正规三补。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

$p=2$ 时 $P=V_4$ 由恒等元及三个双对换组成，是正规子群，故正规化子为全 $A_4$。一个三循环置换那三个非单位元，所以固定部分平凡。$p=3$ 时，八个三循环分别生成四个三阶子群，由 Sylow 共轭可知正规化子的指数为四、阶为三，故正规化子就是 $P$ 自身。固定部分为整个 $C_3$。因此 $A_4^{\rm ab}\cong C_3$，其正规三补为已知阶四的正规子群 $V_4$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

记 $D=[H,P]$。将乘积元素 $u h$（$u\in P,h\in H$）映至 $(uD,h[H,H])$。因 $H$ 在 $P/D$ 上作用为恒等，由乘法公式 $(u h)(u' h')=u(hu'h^{-1})hh'$ 得知该映射为满同态。其核为 $D[H,H]$，由交换子生成，包含于 $[G,G]$；另一方面目标交换，$[G,G]$ 包含于核，故两者相等。因此得到所示同构。此时 $P$ 正规，$N_G(P)=G$，而 $P$ 本身在 $P$ 上共轭平凡，故焦点公式中的 $[N_G(P),P]$ 正是 $D$。第二因子阶不被 $p$ 整除，第一个即为全部 $p$-部分。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

用加法记 $P$。坐标交换 $s$ 给出差 $s(x,y)-(x,y)=(y-x,x-y)$，所有差恰为反对角子群 $D=\{(u,-u)\}$。固定部分为对角子群 $\{(u,u)\}$。因 $p$ 奇，2 可逆，任意 $(x,y)$ 可唯一写为
$$
 \left(\tfrac{x+y}{2},\tfrac{x+y}{2}\right)
 +\left(\tfrac{x-y}{2},-\tfrac{x-y}{2}\right).
$$
所以 $P/D\cong\mathbb Z/p^r\mathbb Z$，可通过 $(x,y)\mapsto x+y$ 诱导。正规化子为全 $G$，其中对换并不逐点固定 $P$，故 $D\ne1$。由正文等价，不存在正规 $p$-补。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

对每个 $p\mid |G|$，焦点公式和平均分解把 $G^{\rm ab}$ 的 Sylow $p$-子群同构于 $P$ 的正规化子固定部分。一个有限阿贝尔群平凡当且仅当每个 Sylow 子群都平凡，故所述完美性判据成立。

对 $A_5$，其阶为60。取四个指定指标上的三个双对换连同单位元组成的 $V_4$，这是 Sylow 2-子群；一个在这四个指标上的三循环通过共轭循环置换三个非单位元，所以该三循环属于 $N_{A_5}(V_4)$ 且其固定子群平凡，正规化子的固定子群亦平凡。Sylow 3-子群取 $P_3=\langle u\rangle$、$u=(123)$；偶置换 $(12)(45)$ 共轭 $u$ 为 $u^{-1}$，故属于 $N_{A_5}(P_3)$。固定于正规化子的元素须满足 $u^i=u^{-i}$，因3为奇数，只能为单位元。Sylow 5-子群取 $P_5=\langle v\rangle$、$v=(12345)$；偶置换 $(25)(34)$ 共轭 $v$ 为 $v^{-1}$，同理其正规化子的固定子群平凡。所选三个子群的阶分别为4、3、5，均为相应 Sylow 子群且阿贝尔；由 Sylow 共轭，其余各同素数的子群也满足该性质。因此完美性判据适用，得 $A_5=[A_5,A_5]$，此论证未使用 $A_5$ 的单性。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**24.1.** 用 $0,1,2$ 代表商的元素。两代表元相加大于2时，减去 $3$ 才恢复指定剩余类代表，故核坐标的因子集为

$$
f(i,j)=\left\lfloor\frac{i+j}{3}\right\rfloor\in\mathbb Z/5\mathbb Z.
$$

商对核的作用平凡。对固定 $i$，$j=0,1,2$ 中产生进位的值恰有 $i$ 个，和为 $i$。乘 $3$ 在 $\mathbb Z/5\mathbb Z$ 中的逆为乘 $2$，所以 $h(i)=2i$。校正后在 $G$ 中的代表是 $s'(i)=i-3(2i)=-5i=10i\pmod{15}$。它是模 $3$ 的群同态截面：$10$ 有阶 $3$ 且模 $3$ 为 $1$。补群为 $\{0,5,10\}$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**24.2.** 记商生成元为 $h$。每个补群恰有一个元素投影到 $h$，所以均由某个 $((x,y),h)$ 生成。它的立方在核中的坐标为

$$
(x,y)+(2x,y)+(4x,y)=(7x,3y)=(0,3y).
$$

因 $3$ 是 $\mathbb Z/7\mathbb Z$ 中的单位，三次幂为单位元当且仅当 $y=0$；在此情形，因商像 $h$ 阶为3，元素 $((x,0),h)$ 的阶恰为3，所生成的群为补群。反之每个补群有唯一投至 $h$ 的元素，所以上述每个 $x\in\mathbb Z/7\mathbb Z$ 给出一一不同的补群，共7个。对标准补群 $H=\{0\}\rtimes C_3$，核 $A=(\mathbb Z/7\mathbb Z)^2$ 的中心化子为 $C_A(H)=\{(x,y):2x=x\}=\{(0,y)\}$，因为中心化生成元等价于中心化整个 $H$。其阶为7，故由补群计数公式得到 $[A:C_A(H)]=49/7=7$，与直接计算一致。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**24.3.** 若补群唯一，则对整个 $G$ 共轭仍是补群（因为 $N$ 正规），故该补群正规。若 $H$ 正规，又 $N$ 正规，则任意 $h\in H,n\in N$ 的交换子同时属于 $H$ 与 $N$，而 $H\cap N=1$，故 $H$ 与 $N$ 逐点交换。结合 $G=NH$ 和交平凡，乘法映射 $N\times H\to G$ 是双射群同态，给内部直积。最后若这样的内部直积存在，则这个 $H$ 正规；定理 24.3 知每个补群均为它的 $N$-共轭，而所有这种共轭都固定它，故补群唯一。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**24.4.** $|A_4|=12$、$|V|=4$，阶三子群与 $V$ 交平凡，乘积因 $V$ 正规而是阶 $12$ 的子群，故等于 $A_4$。反过来任一补群阶必是 $3$。$A_4$ 的八个三循环互为逆的两个三循环生成同一个三阶子群，因此给出四个补群。也可用中心化子复核：$(123)$ 的共轭循环置换 $V$ 中的三个非单位元，故 $C_V(\langle(123)\rangle)=1$，指数为四。取 $v=(12)(34)\in V$，有 $v(123)v^{-1}=(214)$，它固定 $3$，不同于原来固定的 $4$，这给一个具体核内共轭。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**24.5.** 在 $\mathbb Z/p^2\mathbb Z$ 中，唯一阶 $p$ 子群由 $p$ 的全部倍数组成，补群也必须阶为 $p$ 并与此核交平凡，但不存在另一个阶 $p$ 子群，因此补群和补群的共轭类都为零。在二维空间中，任一不同于核直线的直线都是补群；所有直线共有 $(p^2-1)/(p-1)=p+1$ 条，去掉核直线剩 $p$ 条。群交换，每条直线自身构成一个共轭类，故补群数和共轭类数都为 $p$。两个核和商都是阶 $p$，却分别不满足补群存在性与补群共轭性，这表明同一个互素限制对两项结论都重要。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**25.1.** 模11下，$2^2=4\not\equiv1$、$2^5=32\equiv-1\not\equiv1$，且 $2^{10}\equiv1$，所以 $2$ 在模11单位群中的阶为10，所给作用忠实。核及商均循环，故 $G$ 可解。对于 $\pi=\{2,5\}$，Hall 子群的阶为10；与正规核 $C_{11}$ 交平凡且子群积阶为110，故它们恰为该核的补群。标准补群在核的加法坐标上以乘2的方式作用，固定点满足 $2x=x$，所以只有零元。由推论24.4，补群数为 $[C_{11}:1]=11$；全部补群互相共轭且多于一个，故无正规补群。对于 $\pi=\{5,11\}$，Hall 子群阶55，必包含 $C_{11}$，因为与该正规核相乘仍为 $\pi$-子群，其阶不能超过55。商 $C_{10}$ 中唯一五阶子群的全原像即唯一 Hall 子群，为正规子群，由核生成元与 $h^2$ 生成。对于 $\pi=\{2,11\}$，同理得到唯一正规的阶22 Hall 子群，由核生成元与 $h^5$ 生成；因 $2^5\equiv-1\pmod{11}$，该生成元作用于核为取逆。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**25.2.** $H\cap N$ 与 $HN/N\cong H/(H\cap N)$ 都是 $\pi$-群。第二同构定理和指数公式给

$$
[N:H\cap N]=[HN:H]\mid[G:H],\qquad
[G/N:HN/N]=[G:HN]\mid[G:H].
$$

两个指数都不含有 $\pi$ 中的素因子，故相应子群分别为 Hall $\pi$-子群。不论 $G$ 是否可解，只要 $H$ 已存在，上述指数关系即给出结论。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**25.3.** 对任一 $\pi$-子群 $K$ 和任一 $p\notin\pi$，投影 $\operatorname{pr}_p(K)$ 的阶既整除 $|K|$（同态像），又是 $p$ 的幂（$P_p$ 的子群），故必为1。因而 $K$ 在所有未选坐标上的投影均为平凡群，故包含于 $\prod_{p\in\pi}P_p$ 中。后者的阶正是 $|G|_\pi$，且为直积的坐标因子，故正规。任一 Hall 子群包含于其中且与其同阶，故必等于该直积因子。素数集合为空或包含全部素因子时，分别得到平凡子群或全群。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**25.4.** 若 $H\le A_5$、$|H|=12$，则其在五点自然作用中的各轨道大小均整除12。假如没有固定点，轨道大小只能取2、3、4，且总和为5，故只能是两个轨道，大小分别为3与2。因为自然作用忠实，分别限制于这两个轨道可将 $H$ 嵌入 $S_3\times S_2$。由 $H$ 中的置换均为偶置换，像包含于群同态 $(u,v)\mapsto\operatorname{sgn}(u)\operatorname{sgn}(v)$ 的核。该同态满射至 $\{\pm1\}$，故其核阶为 $3!2!/2=6$，不能包含阶12的子群，矛盾。于是 $H$ 固定某个字母，包含于相应的 $A_5$ 点稳定子。后者同构于其余四点的偶置换群 $A_4$，阶12，因此两者相等。对任一指定的固定点，余下任意两个不同字母可用余下三字母上的三循环互相映射，故该稳定子在其余四点上作用传递，从而只共同固定指定的一点。因此五个点稳定子彼此不同，且都为阶12的 Hall $\{2,3\}$-子群；上述论证知没有其他子群。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**25.5.** 所求子群阶为 $6$。中心的 $C_3$ 必包含在每一个这样的子群中，因为与它的子群积仍是 $\{2,3\}$-子群，阶不能超过 $6$。于是阶六子群恰是商 $C_5\rtimes C_2$ 的阶二子群的原像。若记核为 $\langle a\rangle$、反射为 $t$，则 $ta t^{-1}=a^{-1}$，所以五个 $a^j t$（$0\le j<5$）均为阶二，不同元素给不同阶二子群；核中不存在二阶元素。故 Hall 子群恰有五个。$5\equiv1\pmod2$，但 $5\equiv2\pmod3$，否定了模每个所选素数均余 $1$ 的断言。个数仍整除相应指数 $30/6=5$，符合命题 25.2。

</div>

## 第二十六章

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**练习 26.1 解。** 令 $i^2=-1$，四个特征标为 $\chi_j(r^k)=i^{jk}$，$0\le j<4$。内积为 $\tfrac14\sum_{k=0}^{3}i^{(j-l)k}$，$j=l$ 时为一；否则为首项1、公比不为1且公比四次幂为1的等比和，故为零。四个一维不可约表示的维数平方和已等于 $4=|G|$，所以无其他不可约复表示。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**练习 26.2 解。** 在三类恒等、对换、三循环上，平面特征标是 $(2,0,-1)$，平凡和符号特征标分别是 $(1,1,1)$、$(1,-1,1)$。平面特征标与后两者的内积各为 $(2+0-2)/6=0$；其自身范数平方是 $(4+0+2)/6=1$。三者的次数平方和为 $1+1+4=6$，故穷尽不可约表示的同构类。按次数加权后各类分别得到 $1+1+2\cdot2=6$、$1-1+0=0$、$1+1-2=0$，恰是正则特征标。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**练习 26.3 解。** 写 $a=(123)$，则 $z=a+a^2$、$a^3=1$。计算得 $z^2=a^2+2a^3+a^4=z+2$，故 $z^2-z-2=0$ 是所求关系。两个标量是 $2$ 与 $-1$（分别为三循环类大小乘迹，再除次数），两者均为多项式 $T^2-T-2=(T-2)(T+1)$ 的根。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**练习 26.4 解。** 复化后，旋转 $r$ 有两个不同特征值 $i,-i$，其任一不变直线为对应特征线之一。因 $srs^{-1}=r^{-1}$，反射 $s$ 交换这两条特征线，故没有非零真全群不变子空间，平面表示不可约。共轭类恰为 $\{1\},\{r^2\},\{r,r^3\},\{s,r^2s\},\{rs,r^3s\}$。确实，$r$ 共轭各旋转不变而 $s$ 取旋转的逆，得前三类；对任意反射 $r^js$，由呈示有 $r(r^js)r^{-1}=r^{j+2}s$、$s(r^js)s^{-1}=r^{-j}s$，所以共轭保持 $j$ 的奇偶性，而同奇偶性的两个指数可由 $r$ 的共轭得到。又旋转与反射不可能共轭（正规旋转子群内外的成员关系在共轭下不变），故正好五类。平面表示的迹分别为 $2,-2,0,0,0$，使用类大小及次数2得到类和标量 $1,-1,0,0,0$。一维复表示的像交换，呈示要求 $r=r^{-1}$ 在表示中成立且 $s^2=1$；故二生成元的像均为 $\pm1$，四个赋值均满足全部关系且彼此不同。由 $4\cdot1^2+2^2=8$，已穷尽全部不可约复表示。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**练习 26.5 解。** 外张量积特征标是 $\chi_V(g)\chi_W(h)$。其范数平方的双重求和分解为 $\langle\chi_V,\chi_V\rangle\langle\chi_W,\chi_W\rangle=1$；由 Maschke 和正交性，范数平方也等于不可约重数平方和，故恰有一个重数为1的不可约分量。$(g,h)$ 的类恰是 $C_g\times C_h$，类大小相乘，次数也为 $\chi_V(1)\chi_W(1)$。代入（26.2）得类和标量是 $\omega_{\chi_V}(C_g)\omega_{\chi_W}(C_h)$。

</div>

## 第二十七章

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**练习 27.1 解。** $(1+(-1))/2=0$。若 $\zeta$ 为原始三次单位根，则 $(\zeta+\zeta^{-1})/2=-1/2$，非零而且作为非整数有理数不是代数整数。在 $S_3$ 的平面表示中，三循环的两特征值恰为 $\zeta,\zeta^{-1}$（它在置换表示中的第三个特征值 $1$ 位于常向量直线上）。该类大小为二，与次数2不互素；包含类大小因子时的类和标量为 $-1$。此情形不满足推论27.2的互素假设。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**练习 27.2 解。** 设 $V$ 是所给表示空间。标量可逆矩阵的乘积与逆仍为标量（零维空间的情形整个作用平凡，结论亦成立），单位矩阵为标量，故 $Z_\rho$ 为子群。由于 $\rho(hgh^{-1})=\rho(h)\rho(g)\rho(h)^{-1}$，标量矩阵在共轭下保持不变，所以 $Z_\rho\triangleleft G$。若 $\rho$ 忠实，对任意 $g\in Z_\rho$ 及 $h\in G$，有 $\rho([g,h])=\mathrm{Id}_V$，单射性给出 $[g,h]=1$，故 $Z_\rho\le Z(G)$。包含可以严格，例如 $G=C_2$ 的非单位元在复二维表示中作用为 $\operatorname{diag}(1,-1)$。此表示忠实，但该元素为中心元而矩阵不为标量。若 $\rho$ 同时不可约，任意 $z\in Z(G)$ 的表示算子与所有表示矩阵交换，复 Schur 引理给出 $\rho(z)$ 是标量，故 $Z(G)\le Z_\rho$。结合忠实性所给的反向包含得等号。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**练习 27.3 解。** 在 $S_4$，一个三循环的中心化子只能在三点轨道上作用为该循环的幂，并固定剩下的一点，故中心化子就是阶三的 $P=\langle(123)\rangle$。类大小为 $24/3=8$；$P$ 为循环，所以中心就是它自身。由全体双对换加恒等得到 Klein 四元子群 $V_4$：两个不同双对换的积是第三个；集合在共轭下不变。于是 $1\triangleleft V_4\triangleleft A_4\triangleleft S_4$ 的各商分别为阿贝尔群 $V_4,C_3,C_2$，故 $S_4$ 可解且并非单群。命题 27.3 只限制非阿贝尔单群。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**练习 27.4 解。** 非平凡偶置换循环型是双对换、三循环、五循环。双对换在 $S_5$ 的中心化子阶八，其中有一个单对换这个奇置换，所以在 $A_5$ 中中心化子阶四，类大小为 $15$，该类包含该循环类型的全部元素。三循环在 $S_5$ 的中心化子由其幂和其余两点的对换组成，阶六，其中有奇置换，故在 $A_5$ 中阶三，类大小为 $20$，亦包含该循环类型的全部元素。五循环的 $S_5$ 中心化子是其五阶循环群，其中元素均为偶置换；于是每个 $A_5$ 类大小 $60/5=12$，$24$ 个五循环正分成两个类。连同单位元，类大小为 $1,15,20,12,12$。

正规子群的阶因含单位元，必为 $1+12r+15s+20t$，其中 $r\in\{0,1,2\}$、$s,t\in\{0,1\}$。枚举得 $1,13,25;\ 16,28,40;\ 21,33,45;\ 36,48,60$，只有 $1,60$ 整除 $60$，故 $A_5$ 为单群。存在含多个元素的共轭类，故非阿贝尔；$12,15,20$ 都含两个不同素因子，不是素数幂。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**练习 27.5 解。** 由 Burnside 两素数可解定理，$G$ 可解且非平凡。若 $G=[G,G]$，则其派生列各项均为 $G$，不能终止于1，矛盾。因此阿贝尔化 $A=G/[G,G]$ 非平凡。$A$ 为有限阿贝尔群，故存在极大真子群 $B$，且 $B$ 正规。由子群对应，$A/B$ 是非平凡有限阿贝尔单群。其任一非单位元生成非平凡正规子群，因单性必生成全群，故为循环群；阶若为合数则有非平凡真子群，矛盾，所以阶为某素数。该阶整除 $|A|$，进而整除 $|G|$，必为 $p$ 或 $q$。复合商映射 $G\to A\to A/B$ 给出所需商。并非每个素因子都可得到这样的商：$S_3$ 的符号同态核为 $A_3$，故派生子群包含于 $A_3$；因 $S_3$ 非阿贝尔，派生子群非平凡，而 $|A_3|=3$，故派生子群恰为 $A_3$。因此其阿贝尔化为 $C_2$，任意阿贝尔商都是 $C_2$ 的商，故不存在三阶循环商，虽3整除 $|S_3|=6$。

</div>

## 第二十八章　Schreier 加细与 Jordan–Hölder 组成因子

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

将 $C_{12}$ 写成加法群 $\mathbb Z/12\mathbb Z$。第一条列 $C_{12}\triangleright\langle2\rangle\triangleright\langle4\rangle\triangleright0$ 的各项阶为 $12,6,3,1$，组成因子依次为 $C_2,C_2,C_3$。第二条列 $C_{12}\triangleright\langle3\rangle\triangleright\langle6\rangle\triangleright0$ 的各项阶为 $12,4,2,1$，组成因子依次为 $C_3,C_2,C_2$。各相邻项间的正规性由交换性得到；所有指数都是素数，因而各商确为单群。

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

$C_6$ 的三阶子群给出一条 $C_6\triangleright C_3\triangleright1$ 型组成列，因子是 $C_2,C_3$。$S_3$ 的符号同态的核 $A_3=\langle(1\,2\,3)\rangle$ 给 $S_3\triangleright A_3\triangleright1$，因子也是 $C_2,C_3$。前者为阿贝尔群，而 $S_3$ 的 $(1\,2),(2\,3)$ 不交换，故二者不同构。组成因子不足以确定三阶正规核与二阶商的作用。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

令 $V=\{1,(1\,2)(3\,4),(1\,3)(2\,4),(1\,4)(2\,3)\}$。三个非单位元都是二阶且任意两个不同非单位元之积为第三个非单位元，故 $V$ 是 Klein 四元群；共轭保持双对换，故它在 $A_4$ 中正规。于是
$$
S_4\triangleright A_4\triangleright V
\triangleright\langle(1\,2)(3\,4)\rangle\triangleright1
$$
各商阶依次为 $2,3,2,2$，故为组成列。二阶子群在 $V$ 中由交换性得正规；但 $(1\,2\,3)$ 将其非单位元共轭至另一个双对换，所以该项在 $S_4$ 中不正规。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

取 $N=C_4\times\{1\}$，它是投影至第二因子的同态的核，故正规，商为 $S_3$。$C_4$ 由其二阶子群得到两个 $C_2$；$S_3$ 通过 $A_3$ 给出 $C_2$ 和 $C_3$。由命题 28.4 合并得到三个 $C_2$ 和一个 $C_3$，组成长度为四。因子阶相乘为 $2^3\cdot3=24$，与原群阶一致。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

在四元群 $V$ 内，严格介于 $1$ 与 $V$ 的子群都是由某个双对换生成的二阶子群。用 $(1\,2\,3)$ 共轭会循环置换这三个子群，因此没有任何一个在 $A_4$ 中正规，不能在要求原群正规性的列上插入。但阿贝尔群 $V$ 的这些二阶子群在 $V$ 本身均正规，所以 $V/1$ 并不是单群。逐级正规列允许插入二阶子群；要求每项均正规于原群的正规列则不允许插入这些子群。

</div>

## 第二十九章　交错群的单性与对称群的正规子群

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

两个对换各自等于逆，且 $(1\,2)(2\,3)=(1\,2\,3)$，所以交换子是 $(1\,2\,3)^2=(1\,3\,2)$，给出一个属于派生子群的三循环。另一方面直接相乘得 $(1\,2)(3\,4)=(1\,3\,2)(1\,3\,4)$。后一恒等式把支撑不相交的对换乘积表示为三循环乘积，用于 $A_n$ 的生成证明；前一式说明三循环可由 $S_n$ 的交换子得到，用于证明派生子群的反向包含。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

除恒等外，循环类型只有三循环、双对换和五循环。一个三循环的 $S_5$ 中心化子可在三点上取循环幂、在其余两点任意对换，阶为六；其中恰半数偶，故 $A_5$ 的中心化子阶三，类大小二十，已用尽全部三循环。双对换的两个二点循环可交换，并且各自独立翻转，剩余一点固定，中心化子阶 $2\cdot2^2=8$。它含只翻转一对的奇置换，所以偶中心化子阶四，类大小十五，也用尽双对换。五循环的中心化子只含其幂，阶五且全偶，故 $A_5$ 每个五循环类有十二元。总五循环数是 $4!=24$，分成两类。全体类大小为 $1,20,15,12,12$。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

共轭将 $\tau$ 送到 $(2\,3\,5)$，所以
$$
[\sigma,\tau]=(2\,3\,5)(1\,4\,2)=(1\,4\,3\,5\,2)=\rho .
$$
另取 $\upsilon=(1\,4\,3)$。由 $\rho$ 对这三个字母的置换作用，$\rho\upsilon\rho^{-1}=(4\,3\,5)$，故 $[\rho,\upsilon]=(4\,3\,5)(1\,3\,4)=(1\,5\,4)$。两次交换子都在任何含原 $\sigma$ 的正规子群内；这是最小支撑证明中 $3+3$ 类型的具体实例。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

若 $\sigma$ 为偶置换，$A_n$ 是一个包含它的真正规子群；非单位元不属于 $1$，由推论 29.3，正规闭包就是 $A_n$。若 $\sigma$ 为奇置换，则 $1,A_n$ 都不含它，唯一可能的正规子群是 $S_n$，所以正规闭包就是 $S_n$。正规闭包的分类只需考虑符号，并不表示符号相同的元素彼此共轭。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

若目标群交换，同态必把所有交换子映至单位元，故其核包含派生子群 $[S_n,S_n]=A_n$。它于是唯一经过商 $S_n/A_n\cong C_2$ 分解，再从该商映到目标。对循环目标 $C_m$，只需指定 $C_2$ 的非单位生成元的像；以加法写目标，可能的像 $x$ 满足 $2x=0$，共有 $\gcd(2,m)$ 个。所以 $m$ 奇时只有平凡同态，$m$ 偶时还有一个把奇置换映至唯一非零二阶元的同态。

</div>

## 第三十章

### 诱导坐标与 Frobenius 互反

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 单位子群的群代数就是 $\mathbb C$，映射 $a\otimes z\mapsto za$ 给出 $\mathbb C[G]\otimes_\mathbb C\mathbb C\cong\mathbb C[G]$，逆映射为 $a\mapsto a\otimes1$，二者都与左乘相容。这恰为左正则表示。$g=1$ 时作用为恒等，迹为 $|G|$；$g\ne1$ 时，左乘置换群元素且没有固定的基元素，因为 $gx=x$ 会推出 $g=1$，故迹为零。若 $V$ 不可约，按 Frobenius 互反其重数为
$$
\dim\operatorname{Hom}_{\{1\}}(\mathbb C,\operatorname{Res}_{\{1\}}^G V)=\dim V.
$$
同一个结果由正则特征标与 $\chi_V$ 的内积直接得到。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** $S_3$ 的平凡表示、符号表示、二维标准表示分别记为 $\mathbf1,\mathrm{sgn},W$。它们两两不同构且不可约（标准平面的不可约性见第十五章），次数平方和为 $1+1+4=6=|S_3|$，故已列出全部复不可约表示。限制至 $H$ 后，平凡与符号表示仍分别对应两个一维特征标 $\mathbf1_H,\varepsilon$；$W$ 维数二而对换的迹为零，所以特征值 $1,-1$ 各一次，限制表示分解为 $\mathbf1_H\oplus\varepsilon$。互反给出
$$
\operatorname{Ind}_H^{S_3}\mathbf1_H\cong\mathbf1\oplus W,\qquad
\operatorname{Ind}_H^{S_3}\varepsilon\cong\mathrm{sgn}\oplus W.
$$
两者维数均为三，等于子群指数 $[S_3:H]$ 乘原空间维数1。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 写 $\theta((123))=\omega$，则 $H=A_3$ 的三个特征标为 $\mathbf1_H,\theta,\theta^{-1}$。$S_3$ 的平凡与符号表示限制至 $H$ 上都平凡；二维标准表示限制后的特征值为 $\omega,\omega^{-1}$，所以是 $\theta\oplus\theta^{-1}$，这可以直接由三循环在三维置换表示中的作用及常向量直线的分解得到。由互反，
$$
\operatorname{Ind}_{A_3}^{S_3}\mathbf1_H\cong\mathbf1\oplus\mathrm{sgn},
\qquad
\operatorname{Ind}_{A_3}^{S_3}\theta
\cong\operatorname{Ind}_{A_3}^{S_3}\theta^{-1}\cong W .
$$
三个诱导表示均为二维。两个非平凡特征标不同，但由子群之外的对换共轭而互换；诱导至 $S_3$ 后所得表示同构。本章例 30.1 的两个显式矩阵可直接验证该同构：交换基向量就将 $\omega$ 与 $\omega^{-1}$ 互换，同时保持反射矩阵不变。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 陪集集合与四个字母一一对应（$gH$ 对应 $g(4)$）。对固定一个字母的排列，诱导块的迹等于该排列在剩余三字母上的特征标值；对标准平面表示，该值为剩余三字母的固定点数减一。设排列在全部四个字母上的固定点数为 $f$。每个固定字母对应直和分量的迹都是 $(f-1)-1=f-2$，故诱导迹为 $f(f-2)$，没有固定字母时和式为零。依单位元、单对换、双对换、三循环、四循环排列，固定点数为 $4,2,0,1,0$，特征标依次为
$$
8,\quad0,\quad0,\quad-1,\quad0.
$$
这五个共轭类大小分别为 $1,6,3,8,6$；于是平方范数为
$$
\frac{1\cdot64+8\cdot1}{24}=3.
$$
由复表示完全可约和不可约特征标正交性，平方范数等于各不可约重数平方之和；三只能写成三个1的平方之和，因此诱导表示有三个两两不同构的不可约分量，各出现一次。这里尚未判定各成分的同构类型，只判定数目与重数；总维数八与指数乘原维数 $4\cdot2$ 一致。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** 给出映射及逆映射：
$$
\begin{aligned}
F:\ k[G]\otimes_{k[H]}(k[H]\otimes_{k[K]}W)
&\longrightarrow k[G]\otimes_{k[K]}W,\\
a\otimes(b\otimes w)&\longmapsto ab\otimes w,\\
J:\ k[G]\otimes_{k[K]}W
&\longrightarrow k[G]\otimes_{k[H]}(k[H]\otimes_{k[K]}W),\\
a\otimes w&\longmapsto a\otimes(1\otimes w).
\end{aligned}
$$
对纯张量公式，$F$ 满足各变量线性性；外层平衡来自结合律 $(ab)c=a(bc)$，内层平衡由 $(ab)c\otimes w=ab\otimes cw$（$c\in k[K]$）保证，故 $F$ 良定义。$J$ 亦双线性，且对任意 $c\in k[K]$ 有 $J(ac\otimes w)=a\otimes(c\otimes w)=a\otimes(1\otimes cw)$，分别使用外层与内层平衡，所以 $J$ 良定义。直接代入得 $FJ=\operatorname{id}$，并有 $JF(a\otimes(b\otimes w))=ab\otimes(1\otimes w)=a\otimes(b\otimes w)$；纯张量生成全空间，故 $JF=\operatorname{id}$。左乘 $G$ 元素只作用在第一变量 $a$ 上，因此两映射均为 $G$-同态。对于 $K=\{1\}$、$H=C_2\le S_3$，令 $W$ 为任意有限维 $k$-空间（单位子群作用平凡），记 $d=\dim_k W$。则第一步给 $k[C_2]\otimes_k W$，维数 $2d$，再诱导至 $S_3$ 得 $3\cdot2d=6d$ 维；直接诱导得到 $k[S_3]\otimes_k W$，亦为 $6d$ 维。上述互逆映射令两个阶段的陪集基合并成 $S_3$ 的群元素基，且 $G$ 仅在群代数因子上按左正则作用，故所得表示为 $d$ 份左正则表示的直和。在两条路径下，单位元处迹均为 $6d$（作为域 $k$ 中的元素），非单位元处迹均为0。特别地，原空间一维时，两条路径均为六维左正则表示，复特征标在单位元取6、在其余元素取0。

</div>

## 第三十一章

### 双陪集、不可约性与置换模

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

**解 31.1。** 由 $|K|=3$、$|H|=2$、$K\cap H=\{1\}$，子群乘积 $KH$ 阶为6，等于 $G$。因此 $K\backslash G/H$ 只有一个双陪集，取 $x=1$，$J_x=K\cap H=\{1\}$。原非平凡一维表示在单位子群上的限制为平凡表示，所以
$$
\operatorname{Res}_{A_3}^{S_3}\operatorname{Ind}_H^{S_3}\varepsilon
\cong \operatorname{Ind}_{\{1\}}^{A_3}\mathbf1
\cong\mathbb C[A_3].
$$
右边是三维正则表示，分解为 $A_3$ 的平凡、$\theta$ 与 $\theta^{-1}$ 三种一维表示各一次；可由第26章正则表示的重数公式推出，也可对三循环的三个基元素进行三点离散 Fourier 分解。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

**解 31.2。** $H$ 正规，故每个 $g\in G$ 的共轭都给出 $H$ 的自同构。单位元稳定 $\chi$；若 $g,f$ 都稳定，则
$$
\chi((gf)^{-1}h(gf))=\chi(f^{-1}(g^{-1}hg)f)
=\chi(g^{-1}hg)=\chi(h).
$$
若 $g$ 稳定，令原条件中的元素为 $ghg^{-1}\in H$，得 $\chi(ghg^{-1})=\chi(h)$，所以 $g^{-1}$ 稳定。故 $I$ 为子群。一维特征标在 $H$ 的内部共轭下不变，因为 $\mathbb C^\times$ 交换，所以 $H\le I$。对每个双陪集代表 $x$，$J_x=H$，双陪集就是一个 $H$ 陪集。式 (31.2) 末项为 $\dim\operatorname{Hom}_H(\chi_x,\chi)$，两者均为1维表示，若特征标相同则为一，否则任何非零线性映射都不可能等变，故为零。故维数为稳定该特征标的陪集数 $|I/H|=[I:H]$。特别地，$\operatorname{Ind}_H^G\chi$ 不可约当且仅当 $I=H$。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

**解 31.3。** 对两个 $r$ 元子集 $A,B$，设交集大小为 $j$。四个互斥区域 $A\cap B,A\setminus B,B\setminus A,X_0\setminus(A\cup B)$（$X_0$ 表示全部 $n$ 个字母）大小为
$$
j,\quad r-j,\quad r-j,\quad n-2r+j.
$$
非负条件给 $\max(0,2r-n)\le j\le r$；该区间中的每个整数均可通过按所列大小把字母分为四个指定大小的部分而实现。如果两个有序子集对的 $j$ 相同，则在对应四个部分间分别选取双射，合成 $S_n$ 的排列，将一个有序对子映至另一有序对子。反之任何排列都保留 $j$。所以有序点对轨道数为 $r-\max(0,2r-n)+1=\min(r,n-r)+1$，即自同态维数。若作用集合至少有两个元素必有 $1\le r<n$，二重传递等价于恰有两个有序点对轨道，也就是 $r=1$ 或 $r=n-1$。若 $r=0$ 或 $r=n$，只有一个点，按题中限定不计入。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

**解 31.4。** 用 $x=(x_1,x_2,x_3,x_4)\in\mathbb C^4$ 定义 $L(x)_{\{i,j\}}=x_i+x_j$。排列字母与上述求和映射可交换，故 $L$ 等变。若所有两项和都为零，从 $x_1+x_2=x_1+x_3=0$ 得 $x_2=x_3$，再由 $x_2+x_3=0$ 得 $x_2=x_3=0$，推得其余坐标均为零，故 $L$ 单射。自然置换模 $\mathbb C^4=\mathbf1\oplus W$，其中坐标和为零的 $W$ 为三维不可约：任一非零不变子空间均含一个不恒定的向量，与交换两个不同坐标后的向量相减，得到某个非零倍的 $e_i-e_j$，再由全群作用生成 $W$。

所以由等变单射，自然置换表示的平凡一维分量与三维不可约分量（次数不同，故不同构）均在 $V$ 中至少出现一次。由练习31.3，对于 $n=4,r=2$，有 $\dim\operatorname{End}_{S_4}(V)=3$。通过完全可约性取 $L(\mathbb C^4)$ 的二维不变补空间。若补空间含有某个已有不可约分量的额外副本，则其重数从1升至至少2，重数平方和连同另一已有分量至少为 $4+1=5$，矛盾。若补空间分解为两个不可约分量（无论两者同构或不同构），则在已有两个互异分量之外，重数平方和至少再增加2，达到至少4，也矛盾。因此补空间是一个与已有两分量均不同构的二维不可约表示。三个不可约分量的维数分别为
$$
1,\qquad3,\qquad2.
$$
所以该二维不变补空间不能分解为两条一维不变子空间。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

**解 31.5。** 用 $(\mathbb Z/2\mathbb Z)^2$ 的加法坐标表示 $G$。对有序对 $(g,h)$，同步左平移不改变差值 $h-g$；若两个有序对差值相同，则平移量 $g'-g$ 将第一个有序点对映至第二个。所以四种差值对应四个轨道，自同态维数为四。在基 $e_{(p,q)}$ 上定义
$$
v_{a,b}=\sum_{p,q=0}^1(-1)^{ap+bq}e_{(p,q)}
\qquad(a,b\in\{0,1\}).
$$
左平移 $(r,s)$ 后更换求和指标，得到作用标量 $(-1)^{ar+bs}$。四条特征线对应的特征标互异，四个向量也正交：两个不等的索引对至少有一个坐标不同，在相应二值求和上正负抵消。其余三条线皆非平凡，在四维正则表示中各出现一次。式 (31.4) 的右边为 $1+1+1+1=4$，与有序点对轨道的数目一致。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

三个代表是平凡子群 $C_1$、一个对换生成的 $C_2$、一个三循环生成的 $C_3$。各列依此排列，各行依次为单位、对换、三循环，则
$$
 M=\begin{pmatrix}6&3&2\\0&1&0\\0&0&2\end{pmatrix}.
$$
第一列是正则表示；第二列是三点置换，对换固定一点、三循环不固定任何点；第三列是正规子群 $C_3$ 的二陪集置换，三循环固定两个陪集而对换交换两个陪集。故解三角方程得到
$$
 1_G=-\tfrac12\tau_{C_1}+\tau_{C_2}+\tfrac12\tau_{C_3},
 \qquad
 \mathrm{sgn}=\tfrac12\tau_{C_1}-\tau_{C_2}+\tfrac12\tau_{C_3}.
$$
代入三行分别得到 $(1,1,1)$ 与 $(1,-1,1)$，确为所求。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

三个循环子群是 $1,\langle r^2\rangle,C_4$，代表元为 $1,r^2,r$。群交换，若 $g\in C$ 则所有陪集都固定，否则没有；故矩阵是
$$
 M=\begin{pmatrix}4&2&1\\0&2&1\\0&0&1\end{pmatrix}.
$$
$r,r^3$ 都生成 $C_4$，故它们有理共轭，即使两者不是普通共轭，也不能由这些特征标区分。给定函数值向量 $(0,0,1)$，解得最后一个系数为1、第二个系数为−1/2、第一个系数为0。因此函数为 $\tau_{C_4}-\tau_{\langle r^2\rangle}/2$。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

代表为平凡子群、$\langle-1\rangle$、$\langle i\rangle,\langle j\rangle,\langle k\rangle$。前两者位于中心，后三者均为指数二的正规子群，所以全部正规化子皆为 $Q_8$。由 (32.2)，矩阵按阶排列后的对角分别为 $8,4,2,2,2$；上三角矩阵的行列式为其积 $256$。这里三个阶四子群互不共轭，因为它们是互异的正规子群。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

循环子群有三个阶二子群、一个阶三子群和平凡子群。每个非平凡循环子群在循环子群偏序中极大，故其 $b_C=1$。严格包含平凡子群的循环子群为上述四个非平凡子群，故 $b_1=1-4=-3$。阶二子群的正规化子阶二，阶三子群正规，平凡子群正规化子为整个群。代入式（32.4） 得 $6\cdot1_G=-3\tau_{C_1}+6\tau_{C_2}+3\tau_{C_3}$。两边除六，正好是练习 32.1 的平凡特征标展开。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

仅有平凡子群与全群两个循环子群，评价在单位与任一非单位元上的矩阵为 $\begin{pmatrix}p&1\\0&1\end{pmatrix}$。因此
$$
 f=\frac{A-B}{p}\tau_1+B\tau_G .
$$
由基的唯一性及 $A,B$ 为整数，该函数属于循环置换特征标的整数线性组合当且仅当 $p$ 整除 $A-B$。例如仅在单位取一、其他取零的整数值有理类函数不属于上述整格，但乘以 $p$ 后恰是 $\tau_1$。

</div>

## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

三条直线分别由 $(1,0),(0,1),(1,1)$ 生成，记为 $L_1,L_2,L_3$。核关系为
$$
 [G/O]+2[G/G]=[G/L_1]+[G/L_2]+[G/L_3]
 \quad\text{在线性化之后}.
$$
两边分别对应四点正则作用与两个全群固定点的不交并，以及三个二点陪集作用集合的不交并，均为六点。右边三个稳定子都是真子群，无全群固定点；左边两个单点恰是全群固定点，因此不等变同构，却由核等式具有相同的复置换特征标，故复置换表示同构。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

$p=3$ 时直线四条，$B(G)$ 的秩为 $3+3=6$，线性化像的秩（定理 33.2 的基元素数）为 $3+2=5$。关系的单位元值为 $9-4\cdot3+3=0$。任一非零元只落在一条直线上，正则集合固定点数为零、该直线对应的陪集固定点数为3、全群单点集合的三倍为3，故关系值为 $0-3+3=0$。核确为秩一。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

固定直线有两个以它为核的非零线性函数，所以 $\psi_L$ 为两个一维特征标之和，次数为2。在 $L$ 内各非零元处，两个特征标值均为一，和为2；在 $L$ 外，一个值为 $\zeta$、另一个为 $\zeta^2$，和为负一。取 $\mathbb Q[G/L]$ 三维置换表示空间，坐标和为零的子空间维数二，平移作用保持它，复化后特征标为 $\tau_L-\tau_G=\psi_L$，即所需有理实现。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

第一例 $A=1$、所有 $B_L=0$，得 $b=-1/2$，不是整格元素。第二例 $A=4$、所有 $B_L=0$，得 $b=-2$、每个 $c_L=1$，故虚特征标为 $\sum_L\tau_L-2\tau_G$，由基本关系也就是正则特征标 $\tau_O$。第三例 $A=2$，指定直线 $L$ 的 $B_L=2$，其他为零，得 $b=0$、$c_L=1$、其余系数零，所以恰为 $\tau_L$。这些例子说明整数值条件并不等同于虚特征标条件。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

以 $k>0$ 表示零元指示函数的正整数倍的系数，则 $A=k$ 且每个 $B_L=0$。(33.4) 给 $b=-k/p$、全部 $c_L=k/p^2$。同时为整数当且仅当 $p^2\mid k$，故最小正整数倍是 $p^2=|G|$。此时特征标为 $\sum_L\tau_L-p\tau_G$，由 (33.1) 等于 $\tau_O$，即维数 $p^2$ 且其他元素处值零的正则表示特征标。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

**解 34.1。** 记 $H_d$ 为阶 $d$ 的唯一子群，简记其标记为 $u_d$。所有子群正规，所以 $W_{H_d}=G/H_d$。在循环群 $C_6$ 中，分别生成阶1、2、3、6子群的元素数分别为 $1,1,2,2$。由定理 34.1，在各子群处的非平凡同余为
$$
 u_1+u_2+2u_3+2u_6\equiv0\pmod6,\quad
 u_2+2u_6\equiv0\pmod3,\quad
 u_3+u_6\equiv0\pmod2.
$$
全群处的同余模数为一。代入 $(10,4,3,1)$，左侧分别为 $22,6,4$。后两条同余成立，第一条不成立，故这族标记不来自任何虚作用。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

**解 34.2。** 记 $u_i=u_{H_i}$，虚轨道组合系数为 $c_j$。因为群交换，$H_i$ 在 $G/H_j$ 上或者逐点固定该轨道（$i\le j$），或者没有共同固定点（$i>j$）。故
$$
 u_i=\sum_{j=i}^n c_jp^{n-j},\qquad
 c_n=u_n,\quad c_i=\frac{u_i-u_{i+1}}{p^{n-i}}\ (0\le i<n).
$$
系数公式由相邻两式相减得到。所有系数为整数等价于题给相邻差整除条件，且满足条件时由该式构造唯一虚轨道组合。实际有限集合还要求所有系数非负。此直接计算给出与正规化子平均同余等价的更短判据，不能仅由相邻素数指数的模 $p$ 同余提高模数得到。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

**解 34.3。** $|G/A|=8/2=4$，所以 $u_O=4$。由式（34.1），非平凡子群 $H$ 在该陪集作用中有共同固定点，当且仅当某个共轭 $g^{-1}Hg$ 包含于 $A$；因为 $|A|=2$，此时只能有 $|H|=2$ 且 $H$ 与 $A$ 共轭。中心子群 $Z\ne A$ 正规，故不与 $A$ 共轭；$B$ 是另一类反射子群。因此八个坐标按 $O,Z,C,A,B,V,W,G$ 依次为 $(4,0,0,2,0,0,0,0)$，其中 $u_A=[N_G(A):A]=4/2=2$。按式（34.5）顺序逐条代入，得到左端 $4+0+0+2\cdot2+0=8$、$0+0+0+0=0$、$2+0=2$、$0+0=0$、$0+0=0$、$0+0=0$、$0+0=0$。依次由模数 $8,4,2,2,2,2,2$ 整除，所以全部同余成立。特别地，$A$ 所固定的陪集恰为 $gA$（$g\in N_G(A)$），有 $[N_G(A):A]=2$ 个，而 $Z$ 无固定点。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

**解 34.4。** $K/H$ 是二维向量空间，非零向量按所生成的一维子空间划分为 $p+1$ 类，每条直线有 $p-1$ 个非零元素。令 $\mathscr L$ 为 $H$ 与 $K$ 之间、满足 $[L:H]=p$ 的子群集合。每条商空间直线对应唯一这样的 $L$。由 (34.3) 得
$$
 u_H+(p-1)\sum_{L\in\mathscr L}u_L\equiv0\pmod{p^2}.
$$
商群不是循环群，任一陪集均不能生成整个 $K/H$，因此 $\langle H,g\rangle$ 从不等于 $K$，式中没有 $u_K$。仍可利用各 $L\triangleleft K$ 的素数指数同余来限制 $u_K$。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

**解 34.5。** 取 $H_0,H_1,H_2$ 依次阶为一、二、四。由练习 34.2，须有 $u_0-u_1$ 被4整除，$u_1-u_2$ 被2整除。$(5,3,1)$ 的第一差为二，不满足，故不存在对应的虚有限集。$(7,3,1)$ 的差依次为四和二，系数为
$$
 c_0=(7-3)/4=1,\quad c_1=(3-1)/2=1,\quad c_2=1.
$$
所以唯一组合为 $[G/H_0]+[G/H_1]+[G/G]$，系数全非负，故由一个七点有限群作用集合实现。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**解 35.1。** 对于四个字母的对称群，$S_4$ 的符号同态的核为 $A_4$，$A_4$ 内由三个双对换和单位元组成的 Klein 四元子群 $V_4$ 正规，$V_4$ 内任一阶二子群 $C_2$ 正规，故链
$$
 \{1\}\triangleleft C_2\triangleleft V_4
 \triangleleft A_4\triangleleft S_4
$$
相邻商阶数依次为二、二、三、二，均循环素数阶。这证明 $S_4$ 可解，子群也可解（其派生项逐项含在对应的原群的派生项内），因此只有平凡完美子群。由定理35.2知整个环只有零和一两个幂等元。$C_4$ 是非平凡交换群，稳定派生项仍为平凡群，所以其存在仅增加子群标记坐标，不增加完美子群类别。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**解 35.2。** 任一自同构把交换子映至相应像元素的交换子，因而将 $[H,H]$ 映到自身，递推将每个派生项映到自身。稳定派生项 $P(H)$ 因而是特征子群。若 $H\le K$，每个 $H$ 的交换子都是 $K$ 的交换子，归纳得 $H^{(j)}\le K^{(j)}$，取两条链都稳定以后的公共指标得 $P(H)\le P(K)$。反向在引理 35.1 利用的是 $K/H$ 可解，从而 $P(K)\le H$，再利用 $P(K)$ 完美使其包含于 $H$ 的所有派生项。若无可解商，第一步可能失效；例如 $\{1\}\triangleleft A_5$，前者完美剩余子群平凡，而后者完美剩余子群是整个 $A_5$。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**解 35.3。** $A_5$ 非阿贝尔单群，所以其交换子群为非平凡正规子群，只能等于 $A_5$。于是 $P(A_5)=A_5$。选 (35.1) 中仅含 $[A_5]$ 的完美子群类。若 $H<A_5$，则 $P(H)\le H$，不可能与 $A_5$ 共轭，故标记为零，整个群自身标记为一。由定理 35.2，这个族确实是一个整幂等元，而且是原始的。此存在性证明无需知道所有其他完美子群类，更不需要计算每个轨道系数。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**解 35.4。** $C_{3^4}$ 为奇素数幂阶群，所以只有两个单位 $\{1,-1\}$，由 $-1$ 生成。对于 $C_{2^4}=C_{16}$，记 $H_3$ 为唯一阶八子群，则四个单位是 $\{1,-1,b,-b\}$，其中
$$
 b=[G/G]-[G/H_3].
$$
这是所需虚轨道组合，两个生成元 $-1,b$ 各为二阶：$-1$ 在所有标记上为负；$b$ 只在真子群处为负，整个群处为正，因此均不是单位群的恒等元且彼此不同。它们的四个乘积各异，生成全部单位。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**解 35.5。** 令八个坐标皆取 $\pm1$。模二的五条条件自动满足。第一式模四的要求蕴含 $u_O=u_Z$：后面三个两倍符号项之和模四为二，因此 $u_O+u_Z$ 模四也必须为二，而此条件当且仅当两符号同号时成立。代入第一式的模八条件，得
$$
 u_O+u_C+u_A+u_B\equiv0\pmod4,
$$
即四个符号的负号数为偶数，乘积等于一。第二式为四符号之和模四为零，也等价于乘积为一。因此全部限制恰是
$$
 u_Ou_Z=1,\quad u_Ou_Cu_Au_B=1,\quad
 u_Zu_Cu_Vu_W=1.
$$
任意选择 $u_O,u_C,u_A,u_V,u_G$ 的五个符号后，依次确定唯一的 $u_Z=u_O$、$u_B=u_Ou_Cu_A$、$u_W=u_Zu_Cu_V$。故约束独立，且共有 $2^5=32$ 个合法标记。由 (35.2)，每个合法族都对应唯一单位，故单位群同构于 $(\mathbb Z/2)^5$。

</div>

## 第三十六章　置换块、点稳定子与仿射本原性

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

点稳定子平凡，由块与子群的对应，含 $0$ 的块恰是 $\mathbb Z/12\mathbb Z$ 的全部子群。每个除数 $d\mid12$ 给出一个大小为 $d$ 的子群 $\langle 12/d\rangle$，因而块大小是 $1,2,3,4,6,12$。四点块为 $\{0,3,6,9\}$，其平移为 $\{1,4,7,10\}$、$\{2,5,8,11\}$；即按模3剩余类的群作用不变分割。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

非平凡块大小必须是四的非平凡真因数，所以只能是二。若取相邻对 $\{0,1\}$，旋转90度得到 $\{1,2\}$，相交却不相同；$\{0,3\}$ 旋转90度同样给出这样的相交。剩下的 $\{0,2\}$ 是对角点对，任何正方形对称将其送到它自己或另一条对角点对 $\{1,3\}$，所以为一个块。两个对角点对构成轨道，群在它们上传递；全体对称有八个，由轨道–稳定子公式，此块的集合稳定子有四个元素。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

若存在非平凡块 $B$，取不同的 $x,y\in B$ 和 $z\notin B$。有序点对上的传递性保证存在 $g$ 将 $(x,y)$ 映至 $(x,z)$。于是 $gB$ 与 $B$ 共同包含 $x$，却含 $B$ 外的 $z$，矛盾。$S_n$ 中任何一对不同点向另一有序不同点对的逐项双射都能扩张成整个点集的置换，因此有序点对上传递，结论成立。$n=2$ 时不存在介于单点和全体之间的大小。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

$W=\{(0,0,0),(0,0,1)\}$ 在交换前两个坐标时不变，是一个二点块。其各陪集由前两坐标 $(a,b)\in\mathbb F_2^2$ 索引，给出四组，每组有两个点。任意平移及交换前两坐标均置换这些组。若将 $L$ 取为全线性群，则任意非零向量都可扩充为一组基，故存在可逆线性变换将一个给定的非零向量映至任一个非零向量。非零不变子空间必包含全部非零向量，即为全空间；按仿射块判据，作用本原。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

因为作用传递且有至少两个点，群不平凡。可解群的派生列终止于平凡群；取最后一个非平凡派生子群，它是阿贝尔特征子群，因而为非平凡阿贝尔正规子群。定理 36.2 于是知它在点集上正则作用，阶为 $p^d$，这也是点集大小。

在 $\mathbb F_2^2$ 上取 $A(x,y)=(y,x+y)$。其矩阵为 $\begin{pmatrix}0&1\\1&1\end{pmatrix}$，行列式为 $1$（在 $\mathbb F_2$ 中），故可逆。它固定零元并将三个非零向量按 $(1,0)\mapsto(0,1)\mapsto(1,1)\mapsto(1,0)$ 循环置换，所以阶为3。由于 $\mathbb F_2$ 上的一维子空间恰含一个非零元素，若存在不变直线，其非零元素须被 $A$ 固定；但无非零固定点，故线性群 $L=\langle A\rangle$ 的作用不可约。取四个平移和该线性群的仿射群 $V\rtimes L$。由仿射本原性判据，此群在四点上本原；其元素由平移量和线性部分唯一确定，作用忠实，群阶为 $|V||L|=4\cdot3=12$。

</div>

## 第三十七章　花环积的内外动作与循环指标

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

选定 $a!$ 种组置换之一后，从每组到其目标组的双射有 $b!$ 种，且可独立选择，所以稳定子群阶为 $(b!)^a a!$。全对称群在这类分割上传递：对两个分割的组任选一一对应，并在每对组内任取一个双射，即得到将一个分割映至另一个分割的置换。故分割数是轨道大小
$$
\frac{(ab)!}{(b!)^a a!}.
$$
分母中的 $a!$ 适用于各组无标号的情形；若各组均有指定标号，则分母不含此因子。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

按复合次序，回返置换为 $(12)(23)(12)=(13)$，固定点 $2$。长度为三的块循环使回返的两个循环长度 $2,1$ 分别乘以三，故全局循环类型为一个长度为六及一个长度为三的循环，恰好覆盖九个点。从第二块算回返，相当于以第一步块内作用的 $(12)$ 共轭原回返置换，其结果为 $(23)$，仍是一个二循环加一个固定点，故得到相同的全局循环类型。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

三阶块群的单位元有三个长度为一的循环，其余两个元素各有一个长度为三的循环。令 $A=(z_1^2+z_2)/2$，$B=(z_3^2+z_6)/2$。代入公式得到
$$
Z_{L\wr K}=\frac{A^3+2B}{3}
=\frac{z_1^6+3z_1^4z_2+3z_1^2z_2^2+z_2^3+8z_3^2+8z_6}{24}.
$$
二色着色时，代入 $A=B=3$，得到 $(27+6)/3=11$ 个轨道。亦可先取块内置换的轨道，以指定颜色出现次数 $0,1,2$ 标记每个块；然后考虑三元组上的循环置换。单位元固定 $3^3$ 个三元组，每个非平凡轮换只固定三个常值三元组，故仍有11个轨道。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

一个长度为 $h$ 的块循环，为实现指定的 $u_C=g_{i_h}\cdots g_{i_1}$，可独立选取前 $h-1$ 个因子，再由乘积关系唯一确定 $g_{i_h}=u_C(g_{i_{h-1}}\cdots g_{i_1})^{-1}$。因此这个循环有 $|L|^{h-1}$ 种取法，$h=1$ 时同样有且仅有一种取法。不同块循环涉及的因子互不相交，将各计数相乘，指数为 $\sum_C(h_C-1)=a-c$。如果只指定回返的循环类型，一般还要乘 $L$ 中具有该类型的回返置换数。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

所有块中的同时交换与三块循环轮换这两个置换互相交换，分别有阶二、三，共同生成一个六阶循环群。群作用在六个点上正则：可先选块，再用是否全局交换选定块内点，且将指定点映至目标点的群元素唯一。故循环类型由元素的阶确定。单位元固定六点，固定着色数为 $2^6$；唯一二阶元素有三个二循环，固定着色数为 $2^3$；两个三阶元素各有两个三循环，各固定 $2^2$；两个六阶元素各有一个六循环，各固定 $2$。由轨道计数公式得 $(64+8+8+4)/6=14$。完整花环积允许各块独立交换两点，阶为 $24$，所得作用的轨道分割更粗，因此得到前题的 $11$ 种。

</div>

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

对 $h\in H$，矩阵 $\rho_V(h)$ 与所有 $\rho_V(g)$ 交换，由 Schur 引理为 $\lambda(h)$ 倍单位矩阵。由表示的同态性质可知 $\lambda:H\to\mathbb C^\times$ 是线性特征标；故限制到 $H$ 为 $\dim V$ 份 $\lambda$ 的直和。任取固定的线性特征标 $\lambda$，它被全部 $G$ 共轭固定，惯性群就是 $G$ 且每个相应的重数是 $\dim V$。代入重数平方和得到
$$
\sum_{V:\ \rho_V|_H=\lambda\operatorname{id}_V}(\dim V)^2=[G:H].
$$
由此可知任何给定的中心线性特征标都至少在一个全群不可约表示上实现，但该表示未必是一维的。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

对换将三轮换共轭为其逆，故将 $\omega$ 映为 $\omega^{-1}\ne\omega$。$H$ 自身固定 $W$，所以 $I=H$。唯一对应的表示是 $\operatorname{Ind}_H^{S_3}W$，维数 $2$，其限制的特征标为两个线性特征标 $W,W^{-1}$ 之和。在单位元迹为 $2$；对换交换两个同型分量，迹为零；任一三轮换迹为 $\omega+\omega^{-1}=-1$。两个三轮换互为逆，所得和相同。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

$H$ 同构于 $C_2^2$。任意非平凡线性特征标的核是一个二阶子群，且三个这样的核各对应一个非平凡特征标。$(123)$ 的共轭作用循环置换三个双对换，故共轭也循环置换三个核与三个特征标。于是非平凡 $W$ 的惯性群是 $H$，诱导的唯一对应表示为三维。在一个双对换上，恰有一个非平凡特征标取 $+1$，另两个取 $-1$，总迹为 $-1$；三轮换不在正规子群 $H$，不保持任何同型分量，总迹为零。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

$s$ 作用为 $(a,b)\mapsto(b,a)$。三个 $a=b$ 的类型在全群下不变，可分别令 $s$ 作用为 $+1$ 或 $-1$；因为 $\chi_{a,a}$ 不变，两种取值均满足半直积的乘法关系。它们就是该类型的全部扩张。这里 $I=G$、$[I:H]=2$，这两个重数各为一的表示已达到重数平方和，因而不存在该固定类型对应的其他不可约表示。另外还有三个二元素轨道（选两个不等元素的无序对），每个惯性群为 $H$，因此各轨道对应一个二维诱导表示。总共有六个一维、三个二维；平方和 $6+3\cdot4=18=|G|$。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

每个正整数重数 $e$ 的平方不超过 $3$，均为一；平方和为三，故恰有三个不可约表示，对应的限制均以重数一含 $W$。四元数群的例子中，限制的类型固定且相关的全群不可约表示只有例中的二维表示 $L$，其重数为二，故诱导表示是 $L\oplus L$。也可在四个 $H$ 陪集上直接计算：中心元素 $1,-1$ 固定每个陪集，分别在每个分量上的作用为乘以 $1,-1$，故迹分别为 $4,-4$；其余元素在 $G/H$ 中是非单位元，左乘不固定任何陪集，迹为零。这和两个二维表示的迹一致，因为例中两个矩阵及其乘积的迹都为零。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

设扩张在 $t$ 上取值 $z$。必要条件是 $z^4=-1$，这已蕴含 $z^8=1$，故也是充分条件。四个值为
$$
z_j=\exp\bigl(\mathrm i(\pi/4+j\pi/2)\bigr),\qquad 0\le j<4 .
$$
商群的生成元 $tH$ 有阶四，四个商特征标在该生成元处取值 $\mathrm i^j$。以 $z_0$ 对应的扩张为基准，与这些特征标张量后得到全部四个不同值。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

记 $\zeta=\exp(2\pi\mathrm i/6)$，第 $j$ 个线性特征标在 $r$ 上取 $\zeta^j$；反射共轭将 $j$ 映至 $-j$。故 $j=0,3$ 的惯性群为 $D_{12}$，其余为 $H$。前两种类型可分别令 $s=\pm1$，得到四个一维表示。其余两个轨道为 $\{1,5\}$、$\{2,4\}$，各对应一个二维诱导表示。在编号为 $j,-j$ 的两条特征线上，$r^a$ 作用分别为 $\zeta^{ja},\zeta^{-ja}$，所以迹为两者之和；$sr^a$ 交换两条线，迹为零。维数平方和 $4+2\cdot4=12$，与群阶吻合。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

记三种分割为 $12|34$、$13|24$、$14|23$。$(123)$ 在其上作用为三轮换，$(12)$ 固定第一种并交换其余两种，于是该作用的像为 $S_3$。在坐标和为零的二维子空间中，前者的两个特征值是 $\omega,\omega^{-1}$，后者互换这两条特征线，所以没有非零真不变子空间。三个双对换在三种配对上均作用平凡，并与单位元组成正规四元群；故 $A_4$ 的作用经其三阶商因子化，并在这两条特征线上给出两个非平凡特征标。由限制表示可约，符号自扭判据给出该二维表示乘符号后仍同构。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

令 $W$ 为共同不可约分量，$I=I_G(W)$，固定扩张 $\widetilde W$。惯性群对应和定理39.1表明 $V,V'$ 分别由 $\widetilde W\otimes\eta_1$ 与 $\widetilde W\otimes\eta_2$ 诱导得到，其中 $\eta_1,\eta_2$ 为唯一确定的 $I/H$ 线性特征标。记 $\xi=\eta_2\eta_1^{-1}$。设 $G/H=\langle gH\rangle$ 有阶 $m$ 且 $|I/H|=n$，则 $I/H=\langle g^{m/n}H\rangle$。写 $\xi(g^{m/n}H)=\exp(2\pi\mathrm ij/n)$，令 $\eta(gH)=\exp(2\pi\mathrm ij/m)$ 即扩张 $\xi$。对于 $I$-表示 $L$ 及一维 $G$-表示 $E$（特征标为 $\eta$），映射 $t\otimes(v\otimes e)\mapsto(t\otimes v)\otimes te$ 保持平衡关系及 $G$ 作用，并在各陪集分量上为同构，故诱导与该线性特征标的张量相容。于是 $V'\cong V\otimes\eta$ 当且仅当 $\eta|_{I/H}=\xi$，必要性由惯性群对应及扩张的不同构性得到。循环商的特征标限制同态满射，核恰为 $G/I$ 的线性特征标群（$I\trianglelefteq G$，因 $I/H$ 为循环群的子群），阶为 $[G:I]$。每个纤维为该核的陪集，故恰有 $[G:I]$ 个解，唯一当且仅当 $I=G$。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

对任意 $g\in G$，$1+\varepsilon(g)$ 在 $H$ 上等于 $2$，在其余元素上等于 $0$。利用 $|G|=2|H|$ 重写特征标内积：
$$
\frac{1}{|H|}\sum_{h\in H}|\chi(h)|^2
=\frac{1}{|G|}\sum_{g\in G}|\chi(g)|^2(1+\varepsilon(g))
=\langle\chi,\chi\rangle_G+\langle\chi,\chi\varepsilon\rangle_G .
$$
$\chi$ 与 $\chi\varepsilon$ 都不可约，因此前一项为一，后一项为零或一，分别对应符号扭转不保持或保持同构类。限制特征标的自身内积等于其不可约分量重数的平方和。平方和为一恰有一个重数为一的不可约分量；等于二恰有两个不同构且重数为一的不可约分量，同一分量重数二的情形贡献为四，故不可能出现。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

记 $\omega=\exp(2\pi\mathrm i/m)$。代入指标公式得
$$
\nu(\chi_j)=\frac1m\sum_{\ell=0}^{m-1}\omega^{2j\ell}
=\begin{cases}1,&m\mid 2j,\\0,&m\nmid2j.\end{cases}
$$
其中有限等比级数在公比为一时每项为一，否则其和为零。满足 $2j\equiv0\pmod m$ 的 $j$ 恰有 $\gcd(m,2)$ 个，各不可约表示的维数均为一，所以 (40.4) 给出相同的计数。另一方面，群元素 $t^a$ 满足 $(t^a)^2=1$ 当且仅当 $2a\equiv0\pmod m$，得到相同的结果。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

任一反射平方为单位元，平方处的特征标值为 $2$，六个反射的贡献之和为 $12$。六个旋转元素平方处的特征标之和为 $\sum_{a=0}^5(\zeta^{2ja}+\zeta^{-2ja})=0$，因为 $2j$ 对 $j=1,2$ 都不是六的倍数。因此两个二维表示的指标都是 $1$。四个一维表示在 $r,s$ 处分别取 $\pm1$，在任意群元素平方处均取值一，指标也均为 $1$。由 (40.4) 得 $4+2+2=8$。相应元素为单位元、$r^3$ 以及六个反射。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

平凡表示和符号表示均为实一维表示。两个三维表示分别来自四点置换表示的坐标和为零的实子空间及其符号扭转。二维表示来自 $S_4$ 置换四点的三种配对，在 $\mathbb R^3$ 的坐标和为零子空间上的作用；复化后它正是第三十九章的二维不可约表示。这些实表示均可通过平均得到正定不变对称双线性型，再延拓为复双线性型，所以指标全为一。于是 (40.4) 给 $1+1+3+3+2=10$。直接按置换循环类型计算，只有单位元、六个对换和三个双对换，亦为十。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

外张量积在 $(g,h)$ 的特征标为 $\chi_V(g)\chi_W(h)$。其特征标与自身的内积等于两个因子的特征标自身内积之积，因为可按 $g,h$ 分别求和：
$$
\frac1{|G||H|}\sum_{g,h}|\chi_V(g)|^2|\chi_W(h)|^2=1\cdot1=1.
$$
由复特征标正交性，它不可约。再利用 $(g,h)^2=(g^2,h^2)$ 及相同的乘积求和公式，指标为
$$
\frac1{|G||H|}\sum_{g,h}\chi_V(g^2)\chi_W(h^2)=\nu(V)\nu(W).
$$
该分离变量论证利用两个群的独立取值；一般不适用于同一群上的内部张量积。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

$\chi$ 与其逆都不是自对偶，所以 $\nu(U)=0+0=0$。取两条特征线上的基向量为 $u,v$，则 $u\otimes u$ 与 $v\otimes v$ 分别对应特征标 $\chi^2,\chi^{-2}$，均非平凡。两个交叉张量分别对应平凡特征标，所以对称的 $u\otimes v+v\otimes u$ 与交替的 $u\otimes v-v\otimes u$ 分别构成两个不变空间的一组基。取双线性型令 $B(u,v)=B(v,u)=1$、$B(u,u)=B(v,v)=0$，它不变且非退化。此例中指标为零是因为两个不变空间等维，而非均为零空间。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

令生成元作用为角度 $2\pi/3$ 的实平面旋转矩阵 $R=-I/2+(\sqrt3/2)J_0$，其中
$$
J_0=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
矩阵 $R$ 的特征多项式为 $X^2+X+1$，无实根，故无不变实直线，所得实二维表示不可约。复化后两个不同特征值为 $\exp(2\pi\mathrm i/3)$ 及其共轭，故分解为相应的一维特征线。由于 $R=-I/2+(\sqrt3/2)J_0$，与 $R$ 交换当且仅当与 $J_0$ 交换。设实矩阵为 $\begin{pmatrix}a&b\\c&d\end{pmatrix}$，比较其与 $J_0$ 左右相乘的结果，得 $d=a,c=-b$，故全部交换矩阵恰为 $aI+tJ_0$（$a,t\in\mathbb R$）。由 $J_0^2=-I$，映射 $a+t\mathrm i\mapsto aI+tJ_0$ 为实代数同构，故端同态环同构于 $\mathbb C$。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

因为 $\overline{\rho(i)}=-\rho(i)$，而 $A\rho(i)=-\rho(i)A$，所以 $A\overline{\rho(i)}=\rho(i)A$。$\rho(j)=A$ 是实矩阵且与自己交换，故 $J$ 与两个生成元的作用都交换。又 $J^2(v)=A\bar A v=A^2v=-v$。由定理 41.1，不存在任何等变反线性对合；由命题 41.2，四维限制标量后的实表示是不可约的。在端同态环中取 $I(v)=\mathrm iv$ 与 $J(v)=A\bar v$，平方均为 $-\operatorname{id}$，且 $IJ=-JI$，分别对应四元数的两个虚单位，乘积对应第三个。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

旋转的角度严格介于 $0$ 和 $\pi$ 之间，故没有不变一维实子空间，实表示不可约。复化后，旋转有两个不同的特征值 $\exp(\pm 2\pi\mathrm i j/m)$；任何非零真复子模只能是其中一条特征线，但反射把旋转变为其逆，交换两条线，所以复化仍不可约。它具有给定的实形式，指标为一。由实型结论，端同态环为 $\mathbb R$；也可直接计算，与旋转矩阵交换的实矩阵是 $aI+bJ_0$，而反射将 $J_0$ 共轭为 $-J_0$，于是 $b=0$。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

令 $t$ 生成 $C_4$。四个复不可约表示都是一维，$t$ 的值依次为 $1,-1,\mathrm i,-\mathrm i$。前两个指标为一，对应两个不同构的一维实表示，端同态环均为 $\mathbb R$。后两个互为共轭且各非自对偶，共同对应一个二维不可约实表示，可令 $t$ 作用为九十度的平面旋转；其端同态环为 $\mathbb C$。没有指标为负一的复类型，故不存在四元数型表示，因此共有三个不可约实表示的同构类。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

记 $I_V,I_W$ 为两个实空间上乘 $\mathrm i$ 的算子。对任意实线性等变 $T$ 取 $T_L=(T-I_WTI_V)/2$、$T_A=(T+I_WTI_V)/2$，则前者为复线性映射，后者为反线性映射。前者的复维数由 $\operatorname{Hom}_{\mathbb CG}(V,W)$ 确定，后者由 $\operatorname{Hom}_{\mathbb CG}(\overline V,W)$ 确定；后一识别利用到 $\overline V$ 的自然共轭映射为反线性。Schur 引理给出
$$
\dim_{\mathbb R}\operatorname{Hom}_{\mathbb RG}(V_{\mathbb R},W_{\mathbb R})
=2\,\mathbf 1_{V\cong W}+2\,\mathbf 1_{\overline V\cong W}.
$$
若 $V=W$，非自对偶复型的实维数为二；两种自对偶情形的实维数均为四。但正指标时限制标量所得实表示为两个同构实形式的直和，端同态环为 $M_2(\mathbb R)$；负指标时限制标量所得的实表示不可约，端同态环为四元数除环。维数相同并不意味着端同态环同构。

</div>


## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

恒等映射固定七个点。非零纯平移有六个，均无不动点；线性部分非单位元的仿射变换有 $2\cdot7=14$ 个，各固定一点。解方程 $2x+3=x$ 得 $x=-3=4$ （在 $\mathbb F_7$ 中）。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

非恒等平移均无不动点。反射可写为 $x\mapsto a-x$，其不动点满足 $2x=a$。当 $n$ 奇数时，二可逆，故每个反射有唯一不动点；群传递且点稳定子阶为二，故为 Frobenius 作用，Frobenius 核为平移子群。当 $n$ 为偶数时，取 $a=0$ 的反射固定 $0$ 与 $n/2$ 两个不同点，且它在 $n\ge4$ 时并非恒等，故不是 Frobenius 作用。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

$h$ 仅固定 $\alpha$，所以任何与 $h$ 交换的 $x$ 必固定该唯一不动点，即属于 $H$。因此

$$
 |h^G|=\frac{|G|}{|C_G(h)|}
      =\frac{n|H|}{|C_H(h)|}=n|h^H|.
$$

单位元固定全部点，$C_G(1)=G$ 而不是 $H$，其在二群中的共轭类基数均为一。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

$H$ 的两个特征标为平凡特征标和符号特征标，次数都为一。前者的延拓为常值一；后者的延拓在 $K$ 上是一，在 $G\setminus K$ 中每个元素都共轭于 $H$ 的唯一非恒等元，故值为负一。因此后者是一个一维表示的特征标，其表示核恰为 $K$。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

$H$ 的任何非恒等元在 $K\setminus\{1\}$ 上均没有共轭作用的不动点，故每个轨道有 $|H|$ 个元素。所以 $|K|-1$ 个元素按这些轨道等分，得到整除式。若有十三点，$|K|=13$，而五不整除十二，所以此稳定子不存在。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

两个一维特征标由阶二商群拉回得到；各对 $\{j,-j\}$ 选取代表 $j=1,2,3$，得到三个二维特征标。它们在旋转生成元处为 $2\cos(2\pi j/7)$，在反射处为零。次数平方和为 $2\cdot1^2+3\cdot2^2=14$。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

三个一维特征标由三阶补群拉回得到。非零指数划分为 $\{1,2,4\}$ 和 $\{3,5,6\}$ 两个轨道，各对应于一个三维特征标。在平移元素 $1$ 上，值分别为 $\zeta+\zeta^2+\zeta^4$ 和 $\zeta^3+\zeta^5+\zeta^6$。两组指数模七互为相反数；其和在任意平移处所得值互为共轭，在核外均取值零，故两特征标互为复共轭。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

置换矩阵的迹等于不动点数。依次在单位元、非零纯平移和线性部分非单位元的元素上，不动点数为 $p,0,1$。减去平凡特征标后的值依次为 $p-1,-1,0$，分别为唯一的 $p-1$ 维诱导特征标的三个值。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

张量积的特征标为两个特征标的逐点乘积。$K$ 上拉回的 $\tau$ 作用为恒等，特征标值为 $d$；$G\setminus K$ 上 $\chi_\lambda$ 为零。故乘积特征标恒等于 $d\chi_\lambda$，即 $d$ 重直和的特征标。有限群复表示的同构类由其特征标唯一确定，故结论成立。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

将第一轨道 $1,2,4$ 与第二轨道 $3,5,6$ 作配对，所得九个配对指数和按模七依次为 $(4,6,0)$、$(5,0,1)$、$(0,2,3)$。零出现三次，其余每个指数出现一次，故正规核上乘积特征标为三个平凡特征标与全部六个非平凡核特征标。这正是三个拉回的一维特征标与 $\chi_+,\chi_-$ 之和在核上的限制。对于核外元素，积与两个诱导特征标都为零；三个一维特征标之和是三阶补群的正则特征标的拉回，在商非恒等元上亦为零。故两边处处相等。

</div>


## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

可取 $1<\langle r^3\rangle<\langle r\rangle<G$，中间两项是旋转子群的特征子群，且由反射共轭保持，故均在全群中正规。相邻商依次为二、三、二阶循环群。若旋转特征标 $\lambda(r)=e^{2\pi i j/6}$ 满足 $j\not\equiv-j\pmod 6$，反射将其映至不同的逆特征标，故惯性群正是旋转群，诱导得到次数为二的不可约表示。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

由限制为单一同型分量，$A$ 中每个元素在 $W$ 上以标量作用，故对于 $g\in G,a\in A$，有 $\rho(gag^{-1}a^{-1})=\operatorname{id}_W$，所以生成的交换子群 $[G,A]\subseteq\ker W$。等价地，$A$ 的像在 $G/\ker W$ 的中心中，但不保证 $A$ 在 $G$ 的中心中。例如 $G=S_3$、$A=A_3$、$W$ 取符号表示，其核为 $A_3$，但 $A_3$ 非中心子群。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

诱导的张量恒等式在这一情形为 $(\operatorname{Ind}_H^G U)\otimes\eta\simeq\operatorname{Ind}_H^G(U\otimes\eta|_H)$。可由诱导特征标公式直接验证，因为一维特征标是类函数，可将 $\eta(g)$ 替换为 $\eta(x^{-1}gx)$ 代入对 $H$ 的求和。若 $W\otimes\eta$ 由真子群诱导，再与 $\eta^{-1}$ 作张量积即由同一真子群诱导得到 $W$，与原始性矛盾。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

$ij+ji=ik+ki=jk+kj=0$，故 $u^2=i^2+j^2+k^2=-3$。计算得 $r^2=(-1+u)/2$，再乘以 $r$ 得 $r^3=-1$；又 $r^{-1}=(1-i-j-k)/2$，展开 $(1+i+j+k)i(1-i-j-k)/4$ 得 $j$。循环置换 $i,j,k$ 保持四元数乘法与 $r$ 不变，同理依次得到 $j\mapsto k\mapsto i$。因 $-1$ 是中心元素，$q=-r$ 的共轭作用相同，且 $q^3=1$、$q\ne1$。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

第 44.4 节的二维表示在 $Q_8$ 上不可约，故在全群上也不可约。若它是由一维表示诱导，维数公式要求诱导源的子群指数正好为二。但指数二子群给出一个非平凡的二阶商，三阶元素的共轭作用使 $i,j,k$ 具有相同的像，且 $k=ij$ 使得该共同像为单位元；故不存在非平凡的二阶商群。维数二的诱导所需子群不存在。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

逆元为 $(-x,-y,-z+xy)$。代入乘法公式得交换子 $(0,0,xy'-x'y)$。所有这种交换子均在中心；取 $x=1,y=x'=0,y'=z_0$ 时，第三坐标为任意 $z_0$，故中心包含于交换子群。一个元素若对所有 $x',y'$ 交换，则必须有 $x=y=0$，所以中心没有其他元素。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

轨道依次为 $\lambda_{0,1},\lambda_{2,1},\lambda_{1,1}$。在 $(0,1,2)$ 上，三项和为 $\zeta^2(1+\zeta^2+\zeta)=0$；在 $(0,0,2)$ 上各项均为 $\zeta^2$，总和 $3\zeta^2$。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

由定义，$(T_xM_yf)(t)=\zeta^{cy(t+x)}f(t+x)$ 而 $(M_yT_xf)(t)=\zeta^{cyt}f(t+x)$，故 $T_xM_y=\zeta^{cxy}M_yT_x$。对单点示性函数 $e_t$，$M_1 e_t=\zeta^{ct}e_t$，且当 $c\ne0$ 时这些 $p$ 个特征值两两不同。任取非零不变子空间中非零函数 $f$，选取使 $f(t_0)\ne0$ 的坐标 $t_0$，用多项式算子 $\prod_{s\ne t_0}(M_1-\zeta^{cs}I)/(\zeta^{ct_0}-\zeta^{cs})$ 投影到 $e_{t_0}$ 所张成的特征线，得非零向量 $f(t_0)e_{t_0}$，所以不变子空间含该基向量。由 $T_xe_t=e_{t-x}$，随 $x$ 遍历 $\mathbb F_p$ 得全体基向量，故该不变子空间为全空间，表示不可约。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

在模五意义下，$1+2=3$，故 $\rho_1\otimes\rho_2\simeq\rho_3^{\oplus5}$；$1+4=0$，故 $\rho_1\otimes\rho_4$ 同构于全体二十五个 $\eta_{a,b}$ 的直和。维数均为二十五。对偶表示的特征标为复共轭，$\overline{p\zeta^z}=p\zeta^{-z}$，中心外均取值零，所以 $\rho_1^\vee\simeq\rho_4$。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

当 $p=2$，四个 $\eta_{a,b}$ 是一维，此外有一个二维 $\rho_1$，次数平方和 $4+4=8$。因 $1+1=0$，其张量平方为四个不同的一维表示各一次的直和。由群乘法 $(1,1,0)^2=(0,0,1)$，右侧是非单位的二阶中心元素，故 $(1,1,0)$ 阶为四。所以该群并非指数为二的群。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

取 $g$ 遍历 $G/H$ 的左陪集代表元、$h$ 遍历 $H/K$ 的左陪集代表元，则 $gh$ 遍历 $G/K$ 的一组代表元：先按左 $H$ 陪集分类，再在各类中按 $K$ 陪集分类。相应求和 $\sum_g g(\sum_h hfh^{-1})g^{-1}$ 正等于 $\operatorname{Tr}_K^G(f)$。若该和等于恒等映射，则内层相对迹 $\operatorname{Tr}_K^H(f)$ 是 $H$-线性端同态，且其 $H$ 相对迹仍为恒等映射，故相对于 $H$ 投射。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

平凡作用使每一项 $gfg^{-1}$ 等于 $f$，所以相对迹为 $[G:H]f$。若指数在 $k$ 中非零，取恒等映射乘该指数的逆元得到分裂判据；若指数为零，相对迹恒为零而恒等映射非零，不满足相对投射性。例如 $\mathbb F_p$ 上 $C_p$ 的 $p$ 维平凡模不相对于平凡子群投射，虽然维数是 $p$ 的倍数。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

对基向量 $x\in G$，$gfg^{-1}$ 先作用于 $g^{-1}x$，再投影到单位元对应的基线。仅 $g=x$ 时该分量非零，并在最后左乘 $g$ 后得到 $x$。所以相对迹把每个基向量固定，等于恒等。无论群阶是否在域中为零，该等式都成立。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

$k[G/H]\simeq\operatorname{Ind}_H^G k$，本身为从 $H$ 诱导，故相对于 $H$ 投射。任一到平凡表示 $k$ 的 $G$-线性泛函在各陪集基向量处取相同值 $a$（因为传递）。其在所有基向量之和处取值 $[G:H]a=0$，所以没有到常值子模的等变投影能在该子模上为恒等映射，常值子模不分裂。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

$H$ 的指数为三，在 $\mathbb F_2$ 中等于一。令 $S(m)=\sum_{gH}g\otimes g^{-1}m$，该映射是 $G$-线性的，且与 $\epsilon_M$ 复合得到 $3m=m$。通常投射性等价于 $H=\{1\}$ 的相对迹包含恒等映射；指数为六在 $\mathbb F_2$ 中是零，因此所有相对迹的普通矩阵迹都为零。奇数维模的恒等映射普通矩阵迹为一，故不投射。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

有限维不可分解性保证每个非单位端同态幂零，由第一节的引理非单位对加法封闭。因此若它们全非单位，则其和也非单位，不可能是 $1$。若某个 $p_i j_i$ 可逆，用 $(p_i j_i)^{-1}p_i$ 为新的投影，与 $j_i$ 的复合为恒等映射，故 $M$ 是 $B_i$ 的直和项。此处要求某一项的复合可逆，而不仅是非零。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

Sylow $2$ 子群 $P$ 的阶为2且指数3在 $k=\mathbb F_2$ 中可逆，故平凡模相对于任一这样的子群投射。不相对于平凡子群投射，因为群阶6在 $k$ 中为零，平凡模的相对迹恒为零。因此所有二阶子群均为顶点。平凡模 $k$ 限制到 $P$ 后仍为一维不可分解平凡模，由截面判据，$k$ 为 $\operatorname{Ind}_P^G k$ 的直和项，故该一维 $kP$ 模为一个源。交子群定理只保证与某个共轭取交；任意两个二阶子群互相共轭，可以选取共轭使其交为二阶子群，因此无矛盾。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

$W$ 在 $\mathbb F_2$ 上二维。若存在一维不变子空间，其唯一非零向量必须为全群 $S_3$ 固定，即三个坐标相同；非零的 $(1,1,1)$ 不满足坐标和为零。故 $W$ 无真非零子模，因而不可分解。$(1,0,1),(0,1,1)$ 是其一组基，$(12)$ 交换它们，故限制模为秩一自由 $\mathbb F_2 C_2$ 模。Sylow 检测给出 $W$ 投射，故顶点为平凡群。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

任一个顶点 $Q$ 都包含于 $H$ 的某个共轭子群，而正规性使该共轭子群仍等于 $H$。若 $H$ 的阶与 $p$ 互素，$H$ 没有非平凡 $p$ 子群，必 $Q=\{1\}$，于是 $M$ 是通常意义下的投射模。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

对任一顶点 $Q$，由于 $M$ 相对于 $Q$ 投射，存在 $f$ 使 $\operatorname{Tr}_Q^G(f)=1$。对等式两端取普通矩阵迹得到 $\dim_k M=[G:Q]\operatorname{tr}_k(f)$。左边在 $k$ 中非零，则 $p$ 不整除 $[G:Q]$。而 $Q$ 是 $p$ 子群，指数与 $p$ 互素说明其阶为群阶的整个 $p$ 部分，所以 $Q$ 是 Sylow 子群。只使用迹的共轭不变性，不要求群的作用为平凡作用。

</div>

## 第四十八章　射影表示的乘子

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

若循环群由 $g$ 生成，阶为 $m$，对 $g$ 的射影像选取可逆矩阵代表 $T$。因为射影类的 $m$ 次幂为单位元，$T^m=\lambda I$，$\lambda\ne0$。取复数 $z$ 使 $z^m=\lambda^{-1}$，于是 $(zT)^m=I$。令 $g^j$ 映至 $(zT)^j$ 即定义普通表示，而且每个 $g^j$ 的射影像未变，故与原先所选代表元相差非零标量。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

任一参数为单位元时余循环等式由归一化条件成立，其余仅有 $(s,s,s)$ 的等式两端均为 $-1$。取 $b(1)=1,b(s)=i$，则 $(\delta b)(s,s)=i^2=-1$，故在非零复数乘法群中为二余边界。若 $b(s)\in\mu_2=\{1,-1\}$，其平方必为一；对归一化的 $b$ 因此不能给出所需的余边界。即使不预设 $b(1)=1$，归一化的 $\alpha(1,1)=1$ 仍推出这一条件。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

$a d$ 关于两组模二坐标分别线性，所以 $\alpha$ 在每个变量上均为群同态；于是 $\alpha(x,y)\alpha(x+y,z)$ 与 $\alpha(y,z)\alpha(x,y+z)$ 均化为 $\alpha(x,y)\alpha(x,z)\alpha(y,z)$。对 $p=(1,0),q=(0,1)$，有 $\alpha(p,q)=-1,\alpha(q,p)=1$，故 $u_pu_q=-u_qu_p$。交换群的二余边界 $b(x)b(y)/b(x+y)$ 必为对称函数，而这里不对称，所以 $\alpha$ 不是复二余边界。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

对 $U_gU_h=\alpha(g,h)U_{gh}$ 两端取行列式，得
$\alpha(g,h)^d=(\det U_g)(\det U_h)/\det U_{gh}$，故 $[\alpha]^d=1$。本章定理还表明 $[\alpha]^{|G|}=1$。若 $d$ 与 $|G|$ 互素，则由 Bézout 等式得 $[\alpha]=1$，所以该射影表示可通过调整矩阵代表提升为普通表示。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

复合算子得 $T_gT_h(F)=U_gU_h F V_h^{-1}V_g^{-1}$，而 $V_h^{-1}V_g^{-1}=(V_gV_h)^{-1}$。于是 $T_gT_h=(\alpha(g,h)/\beta(g,h))T_{gh}$。当乘子一致时，该公式定义通常的群表示；群平均 $\frac1{|G|}\sum_g T_g$ 投影到不变向量。$F$ 不变当且仅当 $U_g F V_g^{-1}=F$ 对所有 $g$，即 $U_gF=F V_g$，故恰为两个给定表示矩阵族之间的线性交织映射。

</div>

## 第四十九章　交换群的扭曲群代数

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

三个独立配对值的可能取值数分别为 $\gcd(3,6)=3$、$\gcd(3,10)=1$、$\gcd(6,10)=2$ 种，即分别为相应次单位根。归一化和交替性确定对角取值及换序取值，双乘法性唯一延拓到所有元素，而且正文构造可使每组取值对应一个二余循环。因此类数为 $3\cdot1\cdot2=6$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

交换子配对为 $\beta((a,b),(c,d))=\zeta^{2(ad-bc)}$。$\zeta^2$ 的阶为三，在 $(c,d)=(1,0),(0,1)$ 处取值即知退化核为 $R=\{0,3\}\times\{0,3\}$。所以 $|A|/|R|=36/4=9$，每个矩阵块阶数为三，共有四个矩阵块，即 $\mathbb C^\alpha[A]\simeq M_3(\mathbb C)^{\oplus4}$。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

前两个循环因子上的配对非退化：若对 $(1,0),(0,1)$ 的配对都为一，前两个坐标必均为零。第三个坐标不出现在乘子的表达式中，其全部元素均属于退化核，故 $R=\{0\}\times\{0\}\times C_3$。中心是 $\mathbb C[C_3]\simeq\mathbb C^3$；三个矩阵块均为 $M_2(\mathbb C)$，因为 $|A/R|=4$。第三个循环因子的生成元在三块中分别作用为 $1,\xi,\xi^2$（$\xi$ 为三次本原单位根）乘单位矩阵，由此区分三个模的同构类型。若不保留该标量，则第三个因子的射影作用不能区分三个模。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

$XYv_j=\zeta^{j+1}v_{j+1}$，而 $YXv_j=\zeta^jv_{j+1}$，故 $XY=\zeta YX$，下标按模取值时该等式仍成立；$X^n=Y^n=I$。于是

$$
Y^bX^aY^dX^c=\zeta^{ad}Y^{b+d}X^{a+c},
$$

所求乘子为 $\zeta^{ad}$。若非零子空间 $W$ 在全部代表矩阵下不变，则特别在 $X,Y$ 下不变。取 $w=\sum_j c_jv_j\in W$ 非零，选取 $j_0$ 使 $c_{j_0}\ne0$。因 $X$ 的特征值 $\zeta^j$ 两两不同，多项式算子 $\prod_{j\ne j_0}(X-\zeta^jI)/(\zeta^{j_0}-\zeta^j)$ 是到 $v_{j_0}$ 所张成直线的谱投影（空积时为恒等）；该投影保持 $W$，作用于 $w$ 得 $c_{j_0}v_{j_0}$，故 $v_{j_0}\in W$。再反复施加 $Y$ 得所有基向量，因而 $W$ 为全空间。这证明所给代表族不可约。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

扭曲群代数交换当且仅当所有 $u_a,u_b$ 的换序标量为一，即 $\beta=1$；双特征分类定理给出这又等价于乘子类平凡。由矩阵块定理，所有不可约模一维当且仅当每个矩阵块的阶数为一，等价于代数交换。最后，中心的每个原始幂等元对应的块有维数 $|A/R|$，且该块同构于 $M_d(\mathbb C)$，其维数是整数 $d$ 的平方。该推论仅用代数分块计数，无需为交替配对建立标准形。

</div>

## 第五十章　射影特征标

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

若 $h$ 与 $g$ 交换，则 $\alpha(h,g)/\alpha(g,h)=1$，因为两个二余边界表达式的分母同为 $b(hg)=b(gh)$，分子也相同。故每个元素正则。任意的 $h$ 有 $\theta(h,g)=b(g)/b(g_h)$，因为 $g_hh=hg$。由扭曲类函数的变换公式得 $\chi(g_h)/b(g_h)=\chi(g)/b(g)$，所以 $\chi/b$ 是普通类函数；反之，将普通类函数乘以 $b$ 即得扭曲类函数。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

交换群中每个元素的中心化子就是整个群。对 $g=(a,b)$，与 $h=(c,d)$ 的交换标量为 $(-1)^{cb-ad}$，当对任意 $h$ 取值为一时，分别取 $h=(1,0),(0,1)$ 即知 $a,b$ 均为偶数。反之两坐标均为偶数时所有配对均平凡。所以允许取非零值的元素恰为 $(0,0),(0,2),(2,0),(2,2)$；因为它们分别构成单点共轭类，扭曲类函数维数为四。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

对等式 $U_hU_gU_h^{-1}=-U_g$，取迹，左端为 $\chi(g)$，右端为 $-\chi(g)$，故 $\chi(g)=0$。扭曲左正则模中迹为零的原因是 $u_g$ 左乘将基元素指标由 $v$ 映至 $gv$；$g\ne1$ 时没有固定基元素指标，所以迹为零。这个置换事实与正则性无关；例如普通群代数（乘子恒为一）的每个元素都正则，而通常的左正则特征标在所有非单位元仍为零。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

因 $\alpha$ 取值于单位圆，变换标量 $\theta$ 模长为一，$\chi_i(g)\overline{\chi_\ell(g)}$ 在共轭类上不变。将行正交关系中的求和按共轭类合并，可得矩阵
$M_{ij}=\sqrt{|C_j|/|G|}\,\chi_i(g_j)$ 满足 $MM^*=I$。该矩阵为方阵，因为不可约模类型数等于正则类数，故也满足 $M^*M=I$。去除列的两个归一化权重，不同列的内积和为零；同一列的模平方和为 $|G|/|C_j|=|C_G(g_j)|$。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

统一替换 $U_g$ 为 $b(g)U_g$ 后，每个特征标值乘以 $b(g)$，故标准内积中的每一项乘以 $b(g)\overline{b(g)}$。若 $b(g)$ 都在单位圆上，各项均不变。题设调整后的迹函数取值 $(1,2)$，范数平方为 $(1+4)/2=5/2$，不为一。此时调整后的代表元不酉，新乘子在 $(s,s)$ 取 $4$；因此不能直接对这组代表元应用单位圆乘子的正交公式。

</div>

## 第五十一章　二面体双覆盖

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

反射 $r^jt$ 的两种提升是 $(j,1)$ 与 $(j+m,1)$。对任一第一坐标 $i$，平方为 $(i-i+m,0)=(m,0)=z\ne1$。群同态截面必须将原来的反射（阶二）映至平方为单位元的元素；两个可能的提升元均不满足该条件，故没有截面。该障碍与 $m$ 的奇偶无关。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

$m=4$ 时有 $k=1,3$ 两个二维模，正则类为 $\{1\}$ 和 $\{r,r^{-1}\}$，共轭类基数分别为一、二，取代表 $1,r$。由于 $\zeta=e^{\pi i/4}$，特征标表两行为 $(2,\sqrt2)$ 和 $(2,-\sqrt2)$。各行范数的平方为 $(4+2\cdot2)/8=1$，内积为 $(4-2\cdot2)/8=0$。非正则类处的值均为零，不参与求和。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

两个一维模的 $R$ 特征值均为 $-1$，$T$ 的迹分别为 $i,-i$，在 $R^jT$ 处为该值与 $(-1)^j$ 的乘积。两个二维模分别取 $k=1,3$，其旋转的特征值对是 $(\zeta,\zeta^{-1})$ 和 $(\zeta^3,\zeta^{-3})$，在反射提升元处的迹均为零。任一一维模的非零标量代表 $c(g)$ 都满足 $c(g)c(h)=\alpha(g,h)c(gh)$，说明其乘子为复二余边界 $\alpha=\delta c$。但是 $\mu_2$ 扩张的反射的提升元均不为阶二元素，由习题51.1知该扩张不分裂；复标量调整使用了 $i$ 等不在 $\mu_2$ 内的数，两个结论并不冲突。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

$m=6$ 时正则类为 $\{1\},\{r,r^5\},\{r^2,r^4\}$，基数为 $1,2,2$。半周旋转 $r^3$ 与反射的提升元交换次序相差中央元 $z$，故不正则。三个二维模的下标为 $k=1,3,5$；在半周旋转的指定提升处有 $\zeta^{3k}+\zeta^{-3k}=i^k+i^{-k}=0$，因为 $k$ 为奇数。由此直接验证半周旋转处的特征标值为零。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

两个模的中央元 $z$ 均作用为 $-I$，故在张量积上作用为 $+I$，表示通过商群 $D_{10}$ 因子化。取第一、二模中分别对应旋转权 $+1,-1$ 与 $+3,-3$ 的基向量 $v_+,v_-$ 及 $w_+,w_-$。用 $T v_+=v_-$、$T v_-=-v_+$ 及对 $w_\pm$ 的相同关系，可直接看出 $T\otimes T$ 交换同号张量 $v_+\otimes w_+,v_-\otimes w_-$，并将异号张量 $v_+\otimes w_-,v_-\otimes w_+$ 互换且乘以负号。旋转在同号子空间上的特征值为 $\zeta^4,\zeta^{-4}$，在异号子空间上的特征值为 $\zeta^{-2},\zeta^2$，它们都是五次单位根，且各对的两个值互异。两个二维子空间由不交的张量基向量张成，对两生成元均不变，且每对旋转特征线被反射互换，故两子模不可约，整个空间为二者的直和。

</div>

## 第五十二章　Schreier 余类图与自由子群基

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

树边正向由偶点读取 $a$ 到奇点，反向遍历的标号是 $a^{-1}$。从奇点读取正标号 $a$ 是另一条边，即使它同样回到偶点；沿两条正向边连接所得标号为 $a^2$ 而不是 $aa^{-1}$。所以这是一条树外边，连同树路给出一个自由基元，不能仅由端点相同而识别这两条边。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

记顶点为 $0,1,2$，正标号 $a$ 依次沿 $0\to1\to2\to0$ 作用，正标号 $b$ 在各顶点上形成一个环。选 $0\to1,1\to2$ 两条 $a$ 边作为生成树，树路径标签依次为 $1,a,a^2$（这里的 $1$ 指空词）。树外的最后一条 $a$ 边对应基元 $a^3$；三个 $b$ 环分别对应 $b,aba^{-1},a^2ba^{-2}$。这些是所求含四元素的自由基。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

由公式得 $1+5(3-1)=11$。一般地，若 $d\ge2$ 且指数 $n\ge1$ 有限，秩 $1+n(d-1)\ge2$。一个秩至少二的自由群不是循环群，例如其交换化是秩至少二的自由阿贝尔群，不能由一个元素生成。故有限指数子群不可能为循环群。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

若 $Hb^i=Hb^j$，则 $b^i(b^j)^{-1}=b^{i-j}\in\langle a\rangle$。当 $i\ne j$，其约化词非空且全由 $b^{\pm1}$ 组成，不可能等于仅由 $a^{\pm1}$ 组成的词。所以不同的 $i$ 对应不同陪集，故指数为无限；秩公式的有限指数条件在此不成立。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

先读取 $a$，沿树边由偶到奇，不记录树外边字母。依次读取两次 $b$ 都是奇点的树外环，分别记录一次 $aba^{-1}$。再读取 $a^{-1}$ 反向沿树边回到偶点，不记录树外边字母。最后读取 $b$ 在偶点绕树外环，记录 $b$。故所得词为 $(aba^{-1})^2b$；它与原词相等，因为展开后中间的 $a^{-1}a$ 消去。

</div>

## 第五十三章　Stallings 折叠

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

两个圈各从基点 $o$ 先读取 $a$，所以将这两条边折叠，两个中间点识别为 $v$。所得正标号边是 $o\xrightarrow{a}v$，$v\xrightarrow{a}o$，$v\xrightarrow{b}o$，另有各自逆边。每点无相同标号的重复出边，亦无可剪叶子。$b^{-1}a$ 从 $o$ 经 $b$ 边的逆向遍历到 $v$，再读取正标号 $a$ 回 $o$，故属于子群（亦等于 $(ab)^{-1}a^2$）。$ba$ 首步要求从 $o$ 出一条正 $b$ 边，该边不存在，故不属于。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

取基点 $o$，边 $o\xrightarrow a v$，并在 $v$ 设 $b$ 环，每条边配逆向遍历。$o$ 虽度数为1，却是基点，闭路 $aba^{-1}$ 为约化闭路且经过该边的两个方向（中间隔有 $b$ 环），因此不能按非基点剪叶规则删除。若改用 $v$ 为基点，则原基点 $o$ 成为可剪的非基点叶子；余图仅为 $b$ 环，标签子群为 $\langle b\rangle$。一般地，沿标号为 $a$ 的路径将基点从 $o$ 移至 $v$，新子群为 $a^{-1}Ha=\langle b\rangle$，故改变基点得到的是共轭子群而非保留原子群。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

设二边标号圈为 $o\xrightarrow a u\xrightarrow a o$，三边标号圈为 $o\xrightarrow a v\xrightarrow a w\xrightarrow a o$。首先将两条从 $o$ 出发的 $a$ 边折叠，识别 $u=v$。合并后顶点的两条正 $a$ 边再次折叠，得到 $w=o$。原来从 $w$ 到 $o$ 的最后一条边于是成为基点的 $a$ 环；它与从基点到 $u$ 的正 $a$ 边折叠，从而识别 $u=o$。最后仅保留基点的一个 $a$ 环和逆向边，所给子群即 $\langle a\rangle$。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

第一张图有两个点，正 $a$ 循环置换这两个点，只有基点有 $b$ 环；第二张图亦有两个顶点，正 $b$ 循环置换两点，只有基点有 $a$ 环。同步图在基点对读取正标号 $a$ 到 $(1,0)$，或读取正标号 $b$ 到 $(0,1)$。在 $(1,0)$ 仅能沿带符号标号 $a$ 返回基点对，在 $(0,1)$ 只能沿正负 $b$ 返回，因而顶点对两分量均非基点的情形不可达。基点连通分支由两个共用基点的二边标号圈组成，标签分别为 $aa,bb$。故交子群为 $\langle a^2,b^2\rangle$；图有三点四边，生成树有两条边，秩为二。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

$H$ 的核心图是模二指数和对应的陪集图：$a$ 增加第一坐标，$b$ 保持该坐标不变。$K$ 的核心图是模三指数和对应的陪集图：$b$ 增加第二坐标，$a$ 保持该坐标不变。同步图有 $2\cdot3=6$ 个顶点，$a^i b^j$ 从基点可读取至任一顶点 $(i,j)$，每个顶点均有四个带符号标号的出边，因此交子群指数是六。Schreier 秩公式得 $1+6(2-1)=7$。

</div>

## 第五十四章题解

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

原图有 $e=4+3+2=9$ 条无向边（各以正标号边为代表），补全后每个正标号有五条边，共 $15$ 条。对于三种字母分别补 $1,2,3$ 条，共增加六条。连通图的闭路群秩为边数减顶点数加一，因此原子群秩为 $9-5+1=5$，有限覆盖基点稳定子的秩为 $15-5+1=11$。原图的一棵生成树仍是补全图的生成树，新增六条树外边对应自由余因子的六个自由生成元，因此其秩为六。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

取顶点 $o,v$，原图具有一条 $a$ 边从 $o$ 到 $v$，及 $v$ 处的 $b$ 环。原图只有一条树外环边，其基点标签为 $aba^{-1}$。为补全标号 $a$，添加一条正向 $a$ 边从 $v$ 到 $o$；为补全标号 $b$，添加一个在 $o$ 的 $b$ 环。选原 $a$ 边为生成树，三条树外边的基点闭路分别为
$$
 a^2,\quad b,\quad aba^{-1}.
$$
它们构成指数二子群的自由基。在此自由基上定义映射，令 $a^2\mapsto1,b\mapsto1,aba^{-1}\mapsto aba^{-1}$，自由群的泛性质保证映射唯一延拓为到 $H$ 的同态，该同态固定原子群的自由生成元，故为到 $H$ 的收缩。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

原核心图的两个顶点为 $o,v$，$a$ 对应两点之间的二轮换，$b$ 在 $o$ 处有环边。读取 $aba^{-1}$ 时，先到达 $v$，随后缺少 $b$ 出边，故添加新顶点 $z$，令 $v\xrightarrow{b}z$。补全后使 $a$ 交换 $o,v$ 并固定 $z$，$b$ 固定 $o$ 并交换 $v,z$；所得为三顶点完整覆盖。从基点读取 $a^2$ 与 $b$ 均返回 $o$，因此稳定子包含 $H$。而 $aba^{-1}$ 从 $o$ 依次到达 $v,z,z$，终点不为 $o$，所以不在稳定子。

取生成树 $o\xrightarrow{a}v\xrightarrow{b}z$。树外正向边分别为 $v\xrightarrow{a}o,\ z\xrightarrow{a}z,\ o\xrightarrow{b}o,\ z\xrightarrow{b}v$，相应自由基为
$$
 a^2,\quad aba b^{-1}a^{-1},\quad b,\quad ab^2a^{-1}.
$$
原基 $a^2,b$ 是其中的两个基元，故自由余因子由其余两个基元自由生成，秩为二。稳定子秩为 $1+3(2-1)=4$。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

按右作用依次读取自由词，$0\cdot ab=(0\cdot a)\cdot b=1\cdot b=2$，而 $0\cdot ba=(0\cdot b)\cdot a=0\cdot a=1$。三个顶点均可由基点到达，故基点稳定子的指数为三，Schreier 秩公式得秩四。两个相邻对换生成三元对称群（它们与其复合给出两个三轮换，共轭给出第三个对换），故该作用的像为六阶群 $S_3$。作用核的指数为六，不等于仅稳定一点的子群的指数三。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

设 $\mathcal U=\{U\le F:[F:U]<\infty,\ H\le U\}$，由定义 $H\subseteq\bigcap_{U\in\mathcal U}U$。若 $w\notin H$，考虑所给 $U_w\in\mathcal U$，则 $w$ 不在交中，故相等。取 $F$ 对有限右陪集集 $U_w\backslash F$ 的右作用，并定义同态 $\rho(g):v\mapsto v\cdot g^{-1}$ 到有限置换群。$\rho(H)$ 均固定基点，而 $\rho(w)$ 不固定，故 $\rho(w)\notin\rho(H)$，给出有限商分离。

反之，设同态 $\pi:F\to G$ 在有限群 $G$ 中满足 $\pi(w)\notin\pi(H)$，则 $U_w=\pi^{-1}(\pi(H))$ 是包含 $H$ 不含 $w$ 的子群，而且它包含有限指数正规子群 $\ker\pi$，所以具有有限指数。
反之设 $\pi:F\to G$ 为到有限群的同态，且 $\pi(w)\notin\pi(H)$。则 $U_w=\pi^{-1}(\pi(H))$ 为子群，包含 $H$、不包含 $w$，且包含正规子群 $\ker\pi$。由第一同构定理，$[F:\ker\pi]=|\pi(F)|<\infty$；故 $[F:U_w]\le |\pi(F)|<\infty$，得到所需有限指数子群。
</div>

## 第五十五章题解

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

一个词同时固定两个右陪集，当且仅当它满足 $xgx^{-1}\in H$ 与 $ygy^{-1}\in K$，所以闭路群是 $L=x^{-1}Hx\cap y^{-1}Ky$。以 $x$ 作共轭得到
$$
 xLx^{-1}=H\cap xy^{-1}K yx^{-1}=H\cap dKd^{-1},
 \qquad d=xy^{-1}.
$$
因此 $L$ 与这个共轭交同构；换顶点代表可能改变 $d$，但它所属双陪集 $HdK$ 不变。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

核心图是 $m$ 个顶点的正向 $a$ 循环（$m=1$ 时为自环，$m=2$ 时两条正向边分别计数），顶点记为 $i\in\mathbb Z/m\mathbb Z$，$a$ 使指标加一，无 $b$ 边。自纤积顶点 $(i,j)$ 沿 $a$ 同时加一，故差 $i-j$ 保持不变；每个固定差恰确定一个长度 $m$ 的循环分支，因为最小正返回步数为 $m$。分支共有 $m$ 个，每个含 $m$ 条无向几何边与 $m$ 个顶点，秩为一，闭路群由 $a^m$ 生成。差为 $d$ 的分支对应 $Ha^dH$（$0\le d<m$），因为可取代表 $(a^i,a^j)$，相应双陪集为 $Ha^{i-j}H$；这些双陪集两两不同。差为零的分支是对角分支。故有限自纤积判据给出：$H$ 共轭不交当且仅当 $m=1$。其余不对应有限同步图带回路分支的双陪集仅有平凡共轭交。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

核心图由基点 $o$ 处的一个 $a$ 环、从 $o$ 到 $u$ 的一条正向 $b$ 边、$u$ 处的一个 $a$ 环组成；取 $b$ 边为生成树，基本闭路标签为 $a,bab^{-1}$，且图已折叠、无非基点叶。两个非对角顶点 $(o,u),(u,o)$ 各有一个 $a$ 自环，但由于 $o$ 只有正向 $b$ 出边而 $u$ 只有逆向 $b^{-1}$ 出边，二者不能沿 $b^{\pm1}$ 同步移动，各为一个秩一分支。由 $(H,Hb)$ 与 $(Hb,H)$ 得对应双陪集为 $Hb^{-1}H$ 与 $HbH$。$H$ 中所有词的 $b$ 指数和均为零，而这两个代表的指数和分别为负一、正一，故双陪集互异且均非对角。相应非平凡交中分别含 $a\in H\cap b^{-1}Hb$、$bab^{-1}\in H\cap bHb^{-1}$。有限自纤积的非对角分支已穷尽，故除此之外不存在其他非对角异常双陪集。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

两张核心图分别为长度二、长度三的 $a$ 循环。同步图顶点为 $(i,j)\in\mathbb Z/2\mathbb Z\times\mathbb Z/3\mathbb Z$，沿 $a$ 两坐标同时加一。因为二与三互素，沿正向边前进 $0,1,\ldots,5$ 次到达所有六个不同顶点，第六步返回起点；因此同步图是一个长度六的循环，连通，边数与顶点数均六，秩为一。基点闭路群由 $a^6$ 自由生成，恰为 $H\cap K$；该分支也是有限图的唯一带回路分支，对应双陪集 $HK$。其他双陪集所对应的共轭交均为平凡群。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

有限同步图共有 $nm$ 个顶点，其中每个带非空约化闭路的连通分支至少含一个顶点，而且不同分支顶点不相交。根据第五十五章的双陪集对应定理，每个异常双陪集恰对应一个这样的分支，故数目至多 $nm$。若 $H=K$，非对角分支的所有顶点为 $(u,v)$ 且 $u\ne v$，共有 $n(n-1)$ 个；同理可得非对角异常双陪集上界。两个证明仅需要有限生成以保证两张核心图有限，不要求子群在自由群中的指数有限，完整性定理已将无限的 Schreier 图约化成有限同步图。

</div>

## 第五十六章题解

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

各顶点度数超额的总和为
$$
 4(3-2)+2(4-2)=8.
$$
由握手恒等式，约化秩为其一半即四，连通非空无根核心图的自由秩则为五。若延长一条度二路径，相当于细分一条边为两条边并增加一个度二顶点，每次顶点数与边数都增加一，所以 $E-V+1$ 不变。新增顶点对度数超额之和也没有贡献。

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

在含回路的连通分支中，删除一个度数为一的顶点及其唯一关联边，剩下的图仍连通，且顶点数、边数各少一。故 $E-V+1$ 不变。由于原分支有回路，删叶最终不会只剩孤立顶点或空图，因此保留该分支的自由秩。若原分支为树，删叶最终为空，原自由秩为零，约化秩也为零。

把任一最小度数至少为二的子图记为 $D$。由于 $D$ 的某个顶点在任何删除过程成为第一个被删除的 $D$ 顶点之前，都保留它在 $D$ 中的至少两条关联半边，它不可能被作为度数一或孤立顶点删去。故 $D$ 包含于最终无根核心。最终无根核心本身又是这类子图（若为空则没有非空子图存在），所以它恰等于这些子图的并，且不依赖删叶顺序。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

两个子群的约化秩为 $2,4$。经典秩和界为
$$
 \sum_{HdK}\overline r(H\cap dKd^{-1})\le 2\cdot2\cdot4=16.
$$
任一单个共轭交（特别是 $H\cap K$）约化秩至多16，故通常自由秩至多17（单位群的秩零也包含在此上界内）。若第一个子群为循环群，其约化秩为零，那么全部非负项之和至多零，每个共轭交均有约化秩零，即是单位群或循环群；通常秩最多为一。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

由两个指数和同态可得 $[F:H]=2$、$[F:K]=3$。同步图顶点为 $(i,j)\in\mathbb Z/2\mathbb Z\times\mathbb Z/3\mathbb Z$，$a$ 将第一坐标加一，$b$ 将第二坐标加一，两者生成全部顶点。故只有一个连通分支，有六个顶点，交的指数为六。两个子群约化秩分别由 Schreier 公式给为 $2,3$；唯一分支的交群约化秩为六，全部秩和也是六。经典上界为12，而精确值6等于 $\overline r(H)\overline r(K)$。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

全 Schreier 同步图有 $3\cdot7=21$ 个顶点。一般而言，若某连通分支含 $m_i$ 个顶点，则其稳定子作为对应交群的共轭子群在自由群中的指数为 $m_i$，约化秩为 $m_i(4-1)=3m_i$。本题中，每个分支的两坐标投影分别满射到三个和七个右陪集，且各自的纤维大小相等（由群的作用给出纤维间双射）。故 $3\mid m_i$ 且 $7\mid m_i$；由于总顶点数为21，实际上只能有一个分支。不过计算秩和无需先得出分支数，直接利用顶点总数即可：
$$
 3\sum_i m_i=3\cdot21=63.
$$
而 $\overline r(H)=3(4-1)=9,\overline r(K)=7(4-1)=21$，乘积为 $189$，所以所求比为 $63/189=1/3$。不需要知道分支的具体数目与顶点数，因为秩和只用到它们顶点数的和。

</div>

## 第五十七章题解

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

循环约化分解为 $g=a b a^{-1}$，所以平移轴上的顶点恰为 $\{ab^n:n\in\mathbb Z\}$，相邻轴顶点通过一条 $b$ 边相连。$g$ 把 $ab^n$ 映至 $ab^{n+1}$，故最小位移为一；$g^3$ 则将轴顶点平移三条边，最小位移为三且轴相同。单位顶点 $1$ 离轴最近的点为 $a$，距离一，所以
$$
 d(1,g1)=1+2\cdot1=3,\qquad d(a,ga)=1.
$$
也可直接计算 $g1=aba^{-1}$ 的约化词长为三，而 $ga=ab$ 与 $a$ 相距一条 $b$ 边。若改用 $g^3$，由最小位移加两倍轴距的公式，两点的位移分别为五和三。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

设 $[H:L]=d$。考虑 $L,Lh,\ldots,Lh^d$ 这 $d+1$ 个右陪集，其中必有两个相等，设 $Lh^i=Lh^j$ 且 $0\le i<j\le d$，则 $h^j(h^i)^{-1}=h^{j-i}\in L$。取 $m=j-i>0$。非单位自由群元素有无限阶，故 $h^m\ne1$，并且 $A_h=A_{h^m}$。于是 $H$ 的每一条平移轴都来自 $L$ 中的某个非单位元素，另一方向由 $L\subseteq H$ 直接得到，取凸包得 $T_L=T_H$。整个过程只使用了有限右陪集集，未使用商群，所以不要求 $L$ 正规。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

设 $d=[C:H]$，由共度化子定理 $d$ 为正整数，且 Schreier 公式给
$$
 7-1=d(\operatorname{rank} C-1).
$$
因此 $d$ 必须为六的正整数因子，所有满足公式的配对 $(d,\operatorname{rank} C)$ 为
$$
 (1,7),\quad(2,4),\quad(3,3),\quad(6,2).
$$
这只列出满足秩公式的数值配对，具体给定的 $H$ 的共度化子指数需另行确定。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

所有 $a^{4k}$（$k\ne0$）的平移轴均为 $\{a^n:n\in\mathbb Z\}$ 构成的双向测地线，故这就是 $T_H$。若 $g$ 保持该直线，因 $1$ 是其顶点，$g1=g$ 也必须为其顶点，即 $g=a^n$；反之所有 $a^n$ 都平移这条线，故 $C=\langle a\rangle$。由定理共度化子等于 $C$；$C$ 是循环群，所有元素均与 $a^4$ 交换，因此也都是正规化子，而正规化子始终包含于共度化子，故两者相等。指数 $[\langle a\rangle:\langle a^4\rangle]=4$。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

$\varphi$ 为满射，因为 $a$ 的像生成整个 $\mathbb Z$，所以其核 $H_0$ 正规且具有无限指数。$b\ne1$ 属于其核，故非平凡。若它有限生成，则非平凡有限生成正规子群推论要求它在 $F(a,b)$ 中具有有限指数，矛盾，因此它并非有限生成。

另外，对秩二的有限生成子群 $H$，共度化子为某个包含 $H$ 的有限生成自由群 $C$，由 Schreier 公式 $1=[C:H](\operatorname{rank} C-1)$。非负整数的这个乘积为一，故指数为一，$C=H$。任意使 $gHg^{-1}$ 与 $H$ 共度的 $g$ 按定义属于 $C$，因此 $g\in H$。

</div>

## 第五十八章题解

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

全部字符为 $\chi_k(x)=e^{2\pi ikx/5}$，$k=0,1,2,3,4$。由平移平均算子可得
$$
 \theta_k=\frac{e^{2\pi ik/5}+e^{-2\pi ik/5}}2
 =\cos(2\pi k/5).
$$
故特征值连同重数分别为一、两次 $\cos(2\pi/5)$、两次 $\cos(4\pi/5)$。在四个非平凡特征值中，绝对值最大的为 $-\cos(4\pi/5)=\cos(\pi/5)=(1+\sqrt5)/4$，即为中心化谱范数。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

每个字符由 $a=(a_1,a_2,a_3)\in(\mathbb Z/2)^3$ 给出，$\chi_a(x)=(-1)^{a\cdot x}$。令 $k$ 为 $a$ 中的非零分量数，则按三个标准基向量平移时的特征值为
$$
 \theta_a=\frac13\sum_{j=1}^3(-1)^{a_j}=1-\frac{2k}{3}.
$$
所以 $k=0,1,2,3$ 分别产生特征值 $1,1/3,-1/3,-1$，重数依次为 $1,3,3,1$。常数对应 $a=0$，而 $a=(1,1,1)$ 是非平凡字符且特征值为负一，故绝对谱范数为一。这表明每步平移使三个坐标和的奇偶性发生改变，图具有二部性。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

取 $\chi_4(x)=e^{2\pi i4x/8}=(-1)^x$，这是非平凡字符。对 $2,-2,0$，其值都为一，所以谱公式给 $\theta_{\chi_4}=1$。对应的非恒定函数在邻接平均算子作用下保持不变，说明图并非连通：在连通图上，一个实函数若在每个顶点等于所有邻接值的平均，则取最大值的顶点的每个可达邻点也必须达到最大值，逐边传播使函数在全图恒定。也可直接观察，所有平移量均为偶数，所以奇数类与偶数类之间没有边。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

$d=2,Q=100$ 时 $Q^d=10000<10001=N$，满足抽屉原理的严格条件。因此存在一个非平凡字符，其特征值满足
$$
 \theta_\eta\ge1-\frac{2\pi^2}{100^2}
 =1-\frac{\pi^2}{5000}>0.998 .
$$
最后一个不等式利用 $\pi^2<10$。该结论对任意具有所述阶数的有限阿贝尔群及对称平移序列成立，与序列是否生成全群无关。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

取 $Q=16$，则 $2\pi^2/16^2<20/256<0.1$。若 $N>16^d$，式 (58.3) 保证存在一个非平凡特征值
$$
 \theta_\eta\ge1-2\pi^2/16^2>0.9,
$$
与第二大代数特征值不超过 $0.9$ 的要求矛盾。所以 $N\le16^d$，取对数得 $d\ge\log N/\log16$。矛盾来自接近正一的非平凡特征值，与负特征值无关；不需要额外限制负特征值的绝对值。

</div>

## 第五十九章题解

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

利用有限求和换序，
$$
 \begin{aligned}
 \mathbb E(f*g)
 &=\frac1{N^2}\sum_{x,y} f(y)g(y^{-1}x)\\
 &=\frac1{N^2}\sum_y f(y)\sum_{z\in G}g(z)
 =(\mathbb Ef)(\mathbb Eg),
 \end{aligned}
$$
其中每个固定 $y$ 下，$z=y^{-1}x$ 遍历整个群。故当两个函数均为零均值函数时，卷积的平均也为零；事实上只要任一函数平均为零便已足够。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

$f(y)$ 只有在单位元处取一，所以 $(T_fg)(x)=g(x)/N$，即 $T_f=I/N$。函数空间维数为 $N$，在任意正交归一基下该算子有 $N$ 个对角元均为 $1/N$，其余矩阵元素为零。因此
$$
 \|T_f\|_{\mathrm{HS}}^2=\frac N{N^2}=\frac1N.
$$
函数范数平方按约定为 $\frac1N\sum_x|f(x)|^2=1/N$，与引理一致。这里 $f$ 的平均不为零，所以本题只验证一般 Hilbert–Schmidt 范数恒等式，不应用中心化卷积界。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

设 $P$ 为对全部右平移求平均所得算子。对任意 $g$，$(Pg)(x)=\mathbb Eg$，因此 $P$ 是常数空间的正交投影。$T$ 与所有右平移对易，故 $TP=PT$；因 $T$ 将常数函数映为零，$TP=0$，因此 $PT=0$，像包含于常数正交补，不可能包含非零常数分量。

取 $\sigma=\|T\|_{\mathrm{op}}>0$（零范数情形显然成立）。$T^\ast T$ 与右平移对易，其 $\sigma^2$ 特征空间正交于常数，且是非零不变表示空间，因而维数至少 $D$。由非负特征值求和，
$$
 D\sigma^2\le\operatorname{tr}(T^\ast T)
 =\|T\|_{\mathrm{HS}}^2\le1.
$$
故 $\|T\|_{\mathrm{op}}\le D^{-1/2}$。此证明并不要求 $T$ 先表示为卷积算子，只利用其平移对易性与常数条件。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

密度乘积为 $\alpha\beta\gamma=1/8$。误差估计中的三个因子均为 $(1/2)(1-1/2)=1/4$，所以误差界最多为
$$
 \frac1{\sqrt{100}}\sqrt{(1/4)^3}=\frac1{10}\cdot\frac18
 =\frac1{80}.
$$
因此
$$
 \frac9{80}\le\tau(A,B,C)\le\frac{11}{80}.
$$
所求比例的下界严格大于零，所以至少存在一个 $a\in A,b\in B$ 使 $ab\in C$；令 $c=ab$ 即是相应乘积三元组。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

根据式 (59.5)，
$$
 \frac14\le\alpha\le\frac1{1+D^{1/3}},
$$
所以 $1+D^{1/3}\le4$，即 $D^{1/3}\le3$，故 $D\le27$。

若 $H$ 是指数二的正规子群，则 $G/H$ 是二阶循环群，其非平凡字符拉回 $G$ 得非平凡一维表示，故最大可取的 $D$ 为一。补集 $G\setminus H$ 的密度为 $1/2$，且任取两个补集元素，它们在商群中的像均为非单位元，乘积像即为单位元，故乘积落在 $H$ 而不在补集。因此该补集是无积集合；在 $D=1$ 的密度通用界 (59.5) 中，$1/(1+1^{1/3})=1/2$，达到等号。

</div>

## 第六十章题解

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

先计算
$$
 U(a)L(-a^{-1})=
 \begin{pmatrix}0&a\\-a^{-1}&1\end{pmatrix}.
$$
右乘 $U(a)$ 后，
$$
 U(a)L(-a^{-1})U(a)=
 \begin{pmatrix}0&a\\-a^{-1}&0\end{pmatrix}=W(a).
$$
因为 $W(-1)=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$（在特征二中也成立），于是
$$
 W(a)W(-1)=
 \begin{pmatrix}a&0\\0&a^{-1}\end{pmatrix}=H(a).
$$
上述两个恒等式都在任意域中成立，只要 $a\ne0$，因而提供了对角矩阵的幺幂矩阵乘积表示。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

行列式为 $2\cdot1-1\cdot1=1$，故 $g\in\operatorname{SL}_2(\mathbb F_5)$。在 $\mathbb F_5$ 中 $2^{-1}=3$，所以 $c/a=b/a=3$。所求分解为
$$
 L(3)H(2)U(3)
 =\begin{pmatrix}1&0\\3&1\end{pmatrix}
  \begin{pmatrix}2&0\\0&3\end{pmatrix}
  \begin{pmatrix}1&3\\0&1\end{pmatrix}
 =\begin{pmatrix}2&1\\1&1\end{pmatrix}.
$$
最后一个等号按模5运算：上行是 $(2,6)=(2,1)$，下行为 $(6,3+18)=(1,1)$。由此验证所需分解。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

模七的非零平方为
$$
 1^2=6^2=1,\quad2^2=5^2=4,\quad3^2=4^2=2.
$$
因此平方子群为 $\{1,2,4\}$，逆平方子群与其相同。由 (60.3)，$b=1$ 的轨道正是
$$
 \{1\cdot a^{-2}:a\in\mathbb F_7^\times\}=\{1,2,4\}.
$$
因为初始权空间非零，而对角矩阵的共轭给出这些不同权空间之间的同构，所以三个不同权空间均非零，且构成直和。因此表示维数至少为三，与 $(7-1)/2=3$ 一致。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

$\mathbb F_8$ 特征为二。在域中若 $a^2=b^2$，则 $(a-b)^2=0$，从而 $a=b$，所以平方映射是单射。有限集上的单射自映射必为双射，故其在七个非零元素上也是双射。非平凡不可约复表示不能在全部幺幂子群上平凡，否则由生成引理它在整个群上平凡。因此有非零权 $b$。由于 $a^{-2}$ 遍历全部七个非零元素，$ba^{-2}$ 也遍历全部七个非零权参数，这七个不同权空间均非零，直和维数至少七。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

$q=101$ 为奇素数，故 $D_{101}=(101-1)/2=50$；$q=128=2^7$ 为偶数，故 $D_{128}=128-1=127$。相应的射影特殊线性群的非平凡不可约复表示维数分别至少为50与127，由无积集合界 (59.5)，任意无积集合的密度分别满足
$$
 \alpha_{101}\le\frac1{1+\sqrt[3]{50}},\qquad
 \alpha_{128}\le\frac1{1+\sqrt[3]{127}}.
$$
此处使用的是维数下界，而非不可约表示的精确维数。

</div>

## 第六十一章题解

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

$\alpha=\beta=1/5$，故 $D\alpha\beta\ge50/25=2$，$(1-\alpha)(1-\beta)=16/25$。由于函数 $x/(x+c)$ 在 $x>0,c\ge0$ 时单调不减，式 (61.1) 给出
$$
 \frac{|AB|}N\ge\frac2{2+16/25}
 =\frac{25}{33}.
$$
因此补集密度至多 $8/33$。该下界对所有满足条件的子集均成立，并不要求随机选择集合。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

三个子集密度均为 $1/4$，所以
$$
 D\alpha\beta\gamma=64\cdot\frac1{64}=1,\qquad
 (1-\alpha)(1-\beta)(1-\gamma)=\frac{27}{64}<1.
$$
满足严格不等式，故三子集的乘积必为全群。归一化表示次数的主项为 $1/64$，误差界至多
$$
 \frac18\sqrt{(3/16)^3}=\frac{3\sqrt3}{512}.
$$
因此对每一个 $x\in G$，
$$
 \frac{r(x)}{N^2}\ge\frac{8-3\sqrt3}{512}>0.
$$
由 $3\sqrt3<8$ 知下界严格为正，故每个目标元素均有表示。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

将 (61.2) 的三个集合均取为 $A$，对任意目标元素 $x$ 有
$$
 \frac{r_{A,A,A}(x)}{N^2}\ge
 \alpha^3-D^{-1/2}[\alpha(1-\alpha)]^{3/2}.
$$
因 $\alpha>0$，条件 $D\alpha^3>(1-\alpha)^3$ 等价于右侧严格为正（将两个非负项比较后平方并约去正因子）。故每个 $x$ 都有 $a,b,c\in A$ 满足 $abc=x$，即 $A^3=G$。若只有等号，上述下界只能保证表示次数非负，无法排除某些元素的表示次数为零。事实上等号时覆盖确实可能失败：令 $D=1$，取二阶循环群 $G=\{1,t\}$，$t^2=1$，$A=\{t\}$，则 $\alpha=1/2$ 且 $D\alpha^3=(1-\alpha)^3$，但 $A^3=\{t\}\ne G$。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

由有限卷积定义，
$$
 \begin{aligned}
 ((f*g)*h)(x)
 &=\frac1{N^2}\sum_{z\in G}\sum_{y\in G}
       f(y)g(y^{-1}z)h(z^{-1}x)\\
 &=\frac1{N^2}\sum_{y\in G}\sum_{u\in G}
       f(y)g(u)h(u^{-1}y^{-1}x)
 =(f*(g*h))(x).
 \end{aligned}
$$
第二个等号对固定 $y$ 作双射换元 $u=y^{-1}z$。因此卷积满足结合律，但一般不满足交换律。

对于一个常数 $c$ 和零均值函数 $f$，$c*f=c\,\mathbb E f=0$，$f*c=c\,\mathbb E f=0$。任何同时含常数因子和零均值因子的有限卷积展开项，总存在两个相邻因子属于不同类型；将两个相邻异类因子先卷积即得零函数，所以整个项为零。全常数项为常数之积，全中心化项为中心化卷积。这正是 (61.4) 的两项结构。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

所有子集均为同一集合时 (61.8) 对 $\ell$ 因子的条件化为
$$
 D^{\ell-2}(\alpha/(1-\alpha))^\ell>1.
$$
题中 $\alpha/(1-\alpha)=1/3$。三个因子时，左边为 $16/27<1$，不满足充分条件；四个因子时，左边为 $16^2/3^4=256/81>1$，所以 $A^4=G$。两个因子时，左边为 $1/9<1$，也不满足；单个集合的密度本来小于一，不能覆盖全群。因此利用这一充分条件，所需最少因子数为四。它不排除某个具体集合的三因子乘积已覆盖全群。

</div>

## 第六十二章题解

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

四个点记为 $\infty=[1:0]$、$0=[0:1]$、$1=[1:1]$、$2=[2:1]$。矩阵 $U(1)$ 在有限坐标上作用为 $t\mapsto t+1$，固定无穷点，所以置换为 $(0\ 1\ 2)$ 及固定点 $\infty$。矩阵 $W(1)$ 将 $[x:y]$ 映为 $[y:-x]$，所以它交换 $\infty$ 与零，并在非零有限坐标上将 $t$ 送到 $-1/t$。在 $\mathbb F_3$ 中 $-1/1=2$、$-1/2=1$，因此置换为 $(\infty\ 0)(1\ 2)$。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

置换表示在群作用下的不动向量是满足 $f(gx)=f(x)$ 对所有 $x,g$ 均成立的函数。传递性说明任意两点之间存在相应的群元，所以这样的函数必为常值函数。常值函数确实固定，因此固定空间维数恰为一，平凡表示的重数为一。

若整个表示只含两个不等价不可约分量且各重数一，则对易代数维数为 $1^2+1^2=2$。由式 (62.3)，$K$ 对 $X\times X$ 恰有两个轨道。传递性保证对角 $(x,x)$ 为一个轨道；由于至少两个点，非对角集合非空，且它必须构成另一个轨道。即在所有有序不同点对上作用传递，故该作用二重传递。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

$I$ 固定全部 $5+1=6$ 条射影直线，故其 Steinberg 特征标值为 $6-1=5$。$U(1)$ 将有限坐标平移 $t\mapsto t+1$，在有限域中不存在有限固定点，仅固定 $\infty$，因此字符为 $1-1=0$。$H(2)=\operatorname{diag}(2,3)$ 在 $\mathbb F_5$ 上有两个不同特征值 $2,3$，所以恰固定两条坐标轴，字符为 $2-1=1$。这些结果也分别对应标量、非标量重根、具有两个不同域内特征值的三种矩阵类型。

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

$g$ 的迹为零、行列式为一，所以特征多项式为 $T^2+1$。代入 $T=0,1,2$，模三计算分别得 $1,2,2$，均非零，因此它在 $\mathbb F_3$ 上不可约。矩阵在该域中无特征直线，故在射影直线上没有固定点。依式 (62.5)，Steinberg 特征标为 $0-1=-1$。该特征标值虽为负数，表示维数仍为三。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

若矩阵属于中心，它与 $U(1),L(1)$ 均对易；前一交换等式给出左下角为零且两对角元相同，后一交换等式给出右上角为零。故中心元素须为 $aI$，且行列式条件要求 $a^2=1$。反之所有这样的矩阵均在中心内。由于 $F^\times$ 为阶 $q-1$ 的循环群，此方程恰有 $\gcd(2,q-1)$ 个解。由 $\left|\operatorname{SL}_2(\mathbb F_q)\right|=q(q^2-1)$，
$$
 |\operatorname{PSL}_2(\mathbb F_5)|=5\cdot24/2=60,\qquad
 |\operatorname{PSL}_2(\mathbb F_8)|=8\cdot63=504.
$$
有限 Steinberg 表示均下降至射影商群，维数分别为五与八。

</div>

## 第六十三章题解

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

在诱导函数模型中，右协变关系 $f(gb)=\chi(b)^{-1}f(g)$ 表明，对每个左陪集 $gB$ 选取代表，即可独立任取其函数值，再由协变条件唯一确定同一陪集上的所有值。陪集数是 $|G:B|=q+1$，所以维数恰为 $q+1$。

当 $\chi=1$ 时，$f$ 在每个陪集上为常值，因而可视为 $G/B$ 上任意复函数。$G$ 的左乘作用与对应的置换函数作用一致，而上一章的同构 $gB\mapsto g\cdot\infty$ 将该陪集空间等变识别为射影直线。因此 $I(1)$ 是射影直线置换表示，并由上一章分解为平凡表示与 Steinberg 表示。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

计算
$$
 w\begin{pmatrix}a&b\\0&a^{-1}\end{pmatrix}w^{-1}
 =\begin{pmatrix}a^{-1}&0\\-b&a\end{pmatrix}.
$$
当 $a$ 遍历非零域元素、$b$ 遍历整个域时，这恰为所有下三角行列式一矩阵。与上三角子群 $B$ 的交集必须两个非对角元均零，因此恰为 $T=\{H(a):a\ne0\}$。另外直接计算
$$
 w^{-1}\begin{pmatrix}a&0\\0&a^{-1}\end{pmatrix}w
 =\begin{pmatrix}a^{-1}&0\\0&a\end{pmatrix}=H(a^{-1}),
$$
由此验证反演公式。这两条关系给出主系列第二双陪集相容条件。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

$\mathbb F_5^\times$ 是四阶循环群，字符取逆对应编号 $j\mapsto-j\pmod4$。因此自逆参数为 $j=0,2$。编号 $0$ 的诱导表示分解为平凡与五维 Steinberg 分量；编号 $2$ 对应非平凡二次字符，诱导表示也分解为两个不等价不可约分量，维数和为六（仅用本章结论尚不能确定各维数）。编号 $1,3$ 为非自逆参数，依 (63.6) 两个诱导表示的自同态空间维数均为一，故均为六维不可约表示。由于二参数互逆，二者之间的 Hom 空间非零，Schur 引理给出同构；故仅产生一个一般参数的不可约表示等价类。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

当 $q$ 为偶数时，乘法群阶 $q-1$ 为奇数，故其字符群同样是奇数阶循环群。若 $\chi=\chi^{-1}$，则 $\chi^2=1$，其阶整除二，同时整除奇数 $q-1$，只能为一。所以平凡字符是唯一自逆参数。其余 $q-2$ 个参数均非自逆，依式 (63.6) 的自同态空间维数为一，故诱导表示不可约。互异参数给出同构表示当且仅当它们互为逆，因此在 $q-2$ 个参数中，每对互逆参数只计一次，互不等价不可约表示等价类数为 $(q-2)/2$。当 $q=2$ 时这个数是零，亦符合所有参数只有平凡字符的事实。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

生成元 $u$ 的三次幂等于 $-1$。因此
$$
 \chi_j(-1)=e^{2\pi ij\cdot3/6}=(-1)^j .
$$
按中心标量作用的判据，可下降至射影群的恰是偶数编号 $j=0,2,4$；奇数编号 $j=1,3,5$ 的中心作用不是恒等，不能下降。对于三个偶数编号，$j=0$ 的诱导表示是平凡与七维 Steinberg 的直和，所以可约；$j=2,4$ 不是自逆，故均不可约，且互为逆参数，产生同一八维不可约表示。拉回商群不会改变不变子空间，所以在射影群上也保持上述表示的不可约性与直和分解。

</div>

## 第六十四章题解

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

在 $\mathbb F_5^\times$ 中，非零平方元素是 $1,4$，非平方元素为 $2,3$。由于 $-1=4$ 是平方，$\eta(-1)=1$。因此式 (64.4) 为 $T^2=5I$，可选择 $s=\sqrt5$，两个特征值分别为 $\sqrt5,-\sqrt5$，各重数为 $(5+1)/2=3$。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

在 $\mathbb F_3$ 中，$\eta(1)=1,\eta(2)=-1,\eta(0)=0$。按题给代表的顺序，用 $T_{v,w}=\eta(\det(v,w))$ 逐项计算得到
$$
 T=\begin{pmatrix}
 0&1&1&1\\
 -1&0&-1&1\\
 -1&1&0&-1\\
 -1&-1&1&0
 \end{pmatrix}.
$$
该矩阵为实反对称矩阵；各行向量的范数平方均为三，并且两两内积为零，故 $TT^\mathsf T=3I$。又 $T^\mathsf T=-T$，所以 $T^2=-3I$，与 $\eta(-1)=-1$ 的通式一致。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

令 $\Delta=\det(v,z)\ne0$。当 $w=v+tz$ 时，有 $\det(v,w)=t\Delta$、$\det(w,z)=\Delta$，因此行列式乘积的字符值为
$$
 \eta(\det(v,w)\det(w,z))=\eta(t\Delta^2)=\eta(t),
$$
因为 $\Delta\ne0$ 且非零平方的二次字符为一；$t=0$ 时两端均为零。当 $w=z$ 时，第二个行列式为零，故该项为零。所有项相加等于 $\sum_{t\in F}\eta(t)=0$，故 $T^2$ 的每个非对角元素均为零。更换中间代表所乘的缩放因子同样是一个非零平方，所以不影响计算。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

模七非零平方元素是 $1,2,4$，所以 $-1=6$ 非平方、$\eta(-1)=-1$。于是 $T^2=-7I$，两个特征值可取 $\pm i\sqrt7$；由迹为零得各自的特征空间维数为 $(7+1)/2=4$。中心元素 $-I$ 在整个齐次模型上作用的标量为 $\eta(-1)=-1$，限制在两个分量上的算子均为负恒等算子。此中心元素的作用非平凡，因此两个分量都不能下降至 $\operatorname{PSL}_2(\mathbb F_7)$。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

设 $A=T/s$，由 $T^2=s^2I$ 得 $A^2=I$。于是
$$
 P_\pm^2=\frac14(I\pm2A+A^2)=\frac12(I\pm A)=P_\pm,
 \qquad
 P_+P_-=\frac14(I-A^2)=0.
$$
又有 $P_++P_-=I$，因此这两个算子为互补投影。在 $A$ 的特征值为正一的特征空间上，$P_+$ 为恒等算子而 $P_-$ 为零算子；在负一特征空间上则相反。由 $\operatorname{tr}A=\operatorname{tr}T/s=0$ 及 $A^2=I$，两个特征空间维数相等，其和为 $q+1$，故两个投影的秩均为 $(q+1)/2$。

</div>

## 第六十五章题解

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

按 $x=0,1,2,3,4$，平方值为 $0,1,4,4,1$。减一所得余数为 $4,0,3,3,0$，相应字符值为 $1,0,-1,-1,0$，总和为负一。减二所得余数为 $3,4,2,2,4$，字符值为 $-1,1,-1,-1,1$，总和也为负一。两个特例均与式 (65.4) 相符。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

该二次型的对角系数为一与二，均非零，所以非退化。对有限坐标代表 $(t,1)$（$t=0,1,2,3,4$），二次型值 $t^2+2$ 分别为 $2,3,1,1,3$，字符值为 $-1,-1,1,1,-1$，和为负一。无穷直线代表 $(1,0)$ 的二次型值为一，字符值为一。对全部六条直线求和得零，验证式 (65.5)。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

$\mathbb F_5$ 中 $\eta(1)=1,\eta(2)=-1$。按式 (65.9)，选定 $s=\sqrt5$ 后，
$$
 \chi_+(U(1))=\frac{1+\sqrt5}2,\qquad
 \chi_-(U(1))=\frac{1-\sqrt5}2,
$$
而
$$
 \chi_+(U(2))=\frac{1-\sqrt5}2,\qquad
 \chi_-(U(2))=\frac{1+\sqrt5}2.
$$
由于二次字符的符号发生变化，两个分量的特征标值互换，两种情形中两值之和均为一，即整个二次主系列在非平凡幺幂矩阵上的字符值。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

在 $\mathbb F_3$ 中，$\eta(1)=1,\eta(-1)=-1$。取 $s=i\sqrt3$，由式 (65.9) 有
$$
 \chi_\pm(U(1))=\frac{1\pm i\sqrt3}2.
$$
而 $-I$ 为标量矩阵，它在整个诱导表示上作用的标量为 $\eta(-1)=-1$，两个分量维数各 $(3+1)/2=2$，故
$$
 \chi_+(-I)=\chi_-(-I)=-2 .
$$
二者的中心作用相同，因为标量算子限制到任意不变子空间仍是同一个标量。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

在 $\mathbb F_7$ 上 $2^{-1}=4$，所以给定矩阵行列式为一。计算
$$
 Q_g(x,y)=\det\begin{pmatrix}x&2x\\y&4y\end{pmatrix}
          =2xy .
$$
这个二次型的判别式为 $2^2=4\ne0$，故非退化，式 (65.5) 说明辅助迹为零。矩阵有两个不同的域内特征值 $2,4$，它们均为模七非零平方，所以整个诱导表示的特征标为 $\eta(2)+\eta(4)=2$。由 (65.1)，两分量的特征标值等于该值的一半，分别为一与一，相加确为二。

</div>

## 第六十六章题解

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

由 $\omega(v,v)=0$，计算
$$
 (v,z)(-v,-z)=(0,0)=(-v,-z)(v,z),
$$
故逆元为 $(-v,-z)$。逐项计算交换子，
$$
 \begin{aligned}
 (v,z)(w,t)(-v,-z)
 &=\left(w,t+\frac12\omega(v,w)+\frac12\omega(v+w,-v)\right)\\
 &=(w,t+\omega(v,w)),\\
 (w,t+\omega(v,w))(-w,-t)&=(0,\omega(v,w)).
 \end{aligned}
$$
因此两个群元素对易当且仅当 $\omega(v,w)=0$。若 $(v,z)$ 在中心，则对所有 $w\in W$ 该条件成立，由非退化性得到 $v=0$。反之 $v=0$ 时交换子恒为单位元，所以中心恰为 $\{(0,z):z\in F\}$。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

$q=3,m=2$ 时，$W$ 的维数为四，元素个数为 $3^4=81$。故群阶 $|H(W)|=3^5=243$，中心的阶为三，阿贝尔化的阶为81，所以有81个一维不可约表示。中心的非平凡加法字符共有两个，每个对应一个维数 $3^2=9$ 的不可约表示。次数平方和为
$$
 81\cdot1^2+2\cdot9^2=81+162=243 ,
$$
与群阶完全一致。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

利用 $T_xM_{y'}=\psi(x\cdot y')M_{y'}T_x$，两个算子相乘给出
$$
 \rho(x,y,z)\rho(x',y',z')=
 \psi(z+z'+x\cdot y/2+x'\cdot y'/2+x\cdot y')
 M_{y+y'}T_{x+x'}.
$$
由群乘法算得的新中心坐标是 $z+z'+(x\cdot y'-y\cdot x')/2$，再加新点积的一半 $(x+x')\cdot(y+y')/2$，展开合并后等于上式指数。因此群乘法与算子的复合一致。当特征为二时，$2=0$ 没有乘法逆元，原群乘法和点积中的二分之一系数都不能按这里的式子定义，所以需使用不同的中心扩张坐标或其他附加结构，不能沿用此公式。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

$\psi\varphi$ 为中心加法字符 $z\mapsto e^{6\pi iz/5}$，它非平凡。两个表示的维数均为 $q^m=25$，由张量规则，
$$
 \rho_\psi\otimes\rho_\varphi\simeq
 \rho_{\psi\varphi}^{\oplus25}.
$$
两边维数均为 $25^2=625$。而 $\psi\overline\psi=1$，故
$$
 \rho_\psi\otimes\rho_{\overline\psi}\simeq
 \bigoplus_{\chi\in\widehat W}\chi,
$$
其中 $W=F^2\oplus F^2$ 是加法群，每个 $\chi$ 经阿贝尔化拉回为 $H(W)$ 的一维表示。此处 $|\widehat W|=5^4=625$，两边维数一致。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

有限群复表示完全可约，所以任意给定的非零表示可以分解为有限个不可约复表示的直和。中心在整个空间上的作用为某个非平凡字符的标量，因此在每个不变不可约分量上也作用为相同标量。由有限 Stone–von Neumann 唯一性，每个这样的不可约分量都等价于同一个维数为 $q^m$ 的 $\rho_\psi$。设分量数（重数总和）为 $r\ge1$，则维数恰为 $r q^m$。若总维数为 $q^m$，只能 $r=1$，故表示不可约。

</div>

## 第六十七章题解

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

辛变换满足 $\omega(gv,gw)=\omega(v,w)$，所以 $\alpha_g(v,z)=(gv,z)$ 保持 (66.1) 的乘法，其逆映射为 $\alpha_{g^{-1}}$。它固定每个中心元素 $(0,z)$，故扭转表示 $(\rho\circ\alpha_g)(0,z)=\psi(z)I$，与原表示的中心字符相同。扭转表示仍不可约，因为 $\alpha_g$ 是满射，其算子像与原表示相同。由上一章的唯一性，两表示等价，故存在可逆线性算子 $S_g$ 满足
$$
 S_g\rho(h)S_g^{-1}=\rho(\alpha_g(h)).
$$
若存在两个这样的实现 $S_g,S'_g$，则 $(S'_g)^{-1}S_g\rho(h)((S'_g)^{-1}S_g)^{-1}=\rho(h)$ 对所有 $h$ 成立，故由不可约表示的 Schur 引理，$(S'_g)^{-1}S_g$ 是非零标量倍的恒等算子。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

由乘子定义 $S_gS_h=c(g,h)S_{gh}$，按两种结合次序计算三个算子的乘积，
$$
 (S_gS_h)S_k=c(g,h)c(gh,k)S_{ghk},
 \qquad
 S_g(S_hS_k)=c(h,k)c(g,hk)S_{ghk}.
$$
由结合律且 $S_{ghk}$ 可逆，所以 $c(g,h)c(gh,k)=c(h,k)c(g,hk)$，即式 (67.3)。若新算子为 $S'_g=b(g)S_g$，
$$
 S'_gS'_h=b(g)b(h)c(g,h)S_{gh}
 =\frac{b(g)b(h)}{b(gh)}c(g,h)S'_{gh}.
$$
于是新乘子 $c'(g,h)=b(g)b(h)b(gh)^{-1}c(g,h)$，与原乘子相差一个余边界因子。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

当 $m=1$，$(D_a f)(t)=f(a^{-1}t)$，其逆为 $(D_a^{-1}f)(t)=f(at)$。因此
$$
 \begin{aligned}
 (D_aT_xD_a^{-1}f)(t)&=f(a(a^{-1}t+x))=f(t+ax),\\
 (D_aM_yD_a^{-1}f)(t)&=\psi(ya^{-1}t)f(t).
 \end{aligned}
$$
这分别是 $T_{ax}$ 与 $M_{a^{-1}y}$。变换后的点积为 $(ax)(a^{-1}y)=xy$，所以 Weyl 算子 $\rho(x,y,z)$ 中标量 $\psi(z+xy/2)$ 保持不变，由此得到所求辛变换的实现。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

直接展开两次 Fourier 变换：
$$
 (\mathcal F^2 f)(t)
 =q^{-m}\sum_{v\in F^m}f(v)\sum_{u\in F^m}\psi(u\cdot(t+v)).
$$
若 $t+v=0$，内和为 $q^m$；否则对应的非零线性形式满射到 $F$，各值的纤维大小相同，非平凡加法字符求和为零。故仅 $v=-t$ 的项非零，$(\mathcal F^2f)(t)=f(-t)$。反射的平方作用恢复 $f(t)$，所以 $\mathcal F^4=I$，与相应辛旋转 $J^4=I$ 相符。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

在 $\mathbb F_3$ 中 $2^{-1}=2$，所以 $-1/2=-2=1$。令 $\zeta=e^{2\pi i/3}$，而 $0^2=0,1^2=2^2=1$，Gauss 相位为
$$
 \gamma=\frac{1+2\zeta}{\sqrt3}
 =\frac{1+2(-1/2+i\sqrt3/2)}{\sqrt3}=i.
$$
故该例中 $(\mathcal FC)^3=i\mathcal F^2$。对应的辛矩阵满足 $(Jl_1)^3=J^2$，但这些未额外调整相位的酉算子对应的乘积附带一个非平凡单位模标量 $i$，表明该射影关系尚不是普通群表示的关系。

</div>

## 第六十八章题解

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

加法字符值在单位圆上，所以 $\overline{\psi(x)}=\psi(-x)$。因此
$$
 \overline{G(1)}=\sum_t\psi(t^2/2)=G(-1)=\eta(-1)G(1),
$$
最后使用缩放关系 (68.1)。于是
$$
 q=G(1)\overline{G(1)}=\eta(-1)G(1)^2,
$$
故 $G(1)^2/q=\eta(-1)$，即 $\gamma^2=\eta(-1)$。由于 $\eta(-1)=\pm1$，$\kappa^2=\gamma^{-2}=\eta(-1)^{-1}=\eta(-1)$。并且 $|\gamma|=1$ 由 $|G(1)|=\sqrt q$ 得到，从而 $\kappa$ 也为单位模相位。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

对于 $D_aC_bD_a^{-1}$，坐标缩放将 $t$ 换成 $a^{-1}t$，两个坐标缩放算子的二次字符标量 $\eta(a),\eta(a^{-1})$ 相乘为一，故左侧作用为
$$
 f(t)\longmapsto \psi(-b(a^{-1}t)^2/2)f(t)
 =\psi(-a^{-2}bt^2/2)f(t),
$$
即 $C_{a^{-2}b}$。此外 $S^2=\kappa^2\mathcal F^2$，而 $\mathcal F^2f(t)=f(-t)$，$\kappa^2=\eta(-1)$。所以
$$
 S^2 f(t)=\eta(-1)f(-t)=(D_{-1}f)(t).
$$
若缩放算子没有二次字符标量，或 Fourier 算子未采用上述 $\kappa$，在 $\eta(-1)=-1$ 的情形该关系便可能相差一个负号。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

给定矩阵的行列式为 $3-2=1$。因右上角 $b=2\ne0$，属于第二类正规形 $L(u)H(v)JL(w)$。依第 68.4 节公式，
$$
 v=b=2,\qquad u=d/b=3\cdot3=4,\qquad
 w=a/b=1\cdot3=3
$$
均按模五运算。代入正规形矩阵，其各元素为
$$
 vw=2\cdot3=1,\qquad v=2,\qquad
 uvw-v^{-1}=4\cdot2\cdot3-3=1,\qquad uv=4\cdot2=3.
$$
代回正规形矩阵即得 $g$；根据右上角 $b\ne0$，三个参数为 $v=b,u=d/b,w=a/b$，故唯一。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

直接乘法得
$$
 JL(b)J=\begin{pmatrix}-1&b\\0&-1\end{pmatrix}.
$$
右侧正规形 $L(u)H(v)JL(w)$ 在 $u=w=-1/b,v=b$ 时，左上角为 $vw=-1$，右上角为 $b$，右下角 $uv=-1$，左下角 $uvw-v^{-1}=1/b-1/b=0$，所以二者相等。

左侧算子核为 $\kappa^2q^{-1}\sum_u\psi(-bu^2/2+(t+v)u)$。完成平方
$$
 -bu^2/2+(t+v)u=-\frac b2\left(u-\frac{t+v}{b}\right)^2+
                         \frac{(t+v)^2}{2b}
$$
后，求和得到 $G(b)=\eta(b)\sqrt q\,\gamma$；使用 $\kappa^2\gamma=\kappa$，得到 $\kappa\eta(b)q^{-1/2}\psi((t+v)^2/(2b))$。右侧算子核由左剪切、缩放、Fourier 与右剪切分别给出相位 $\psi(t^2/(2b))$、标量 $\eta(b)$、核 $\kappa q^{-1/2}\psi(tv/b)$、相位 $\psi(v^2/(2b))$，相乘得同一表达式。故相应关系不含额外标量。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

$\gamma=i$，所以 $\kappa=\gamma^{-1}=-i$，即 $S=-i\mathcal F$。在模三中 $-1$ 为非平方，$\eta(-1)=-1$。故
$$
 S^2=(-i)^2\mathcal F^2=-\mathcal F^2=-R=D_{-1},
$$
其中 $R f(t)=f(-t)$。未归一的 Fourier 算子满足 $\mathcal F^2=R$，缺少标量因子 $\eta(-1)=-1$；因此未归一算子不满足所需矩阵关系。

</div>

## 第六十九章题解

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

在 $\mathbb F_7$ 中，非零点对可选代表 $1,2,3$，其负元为 $6,5,4$。偶空间的一组基为
$$
 \delta_0,\ \delta_1+\delta_6,\ \delta_2+\delta_5,\ \delta_3+\delta_4;
$$
奇空间的一组基为
$$
 \delta_1-\delta_6,\ \delta_2-\delta_5,\ \delta_3-\delta_4.
$$
所以维数分别为四和三，维数之和为七。模七中 $-1=6$ 非平方，$\eta(-1)=-1$，中心 $-I$ 的作用为 $D_{-1}=-R$。因此在偶空间中为标量负一，在奇空间中是标量正一。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

若 $t^2\ne u^2$，则 $\lambda=-(t^2-u^2)/2\ne0$，故映射 $b\mapsto\lambda b$ 是域的双射。由于 $\psi$ 非平凡，可选 $b$ 使 $\psi(\lambda b)\ne1$。而
$$
 \frac{\psi(-bt^2/2)}{\psi(-bu^2/2)}
 =\psi(-b(t^2-u^2)/2)=\psi(\lambda b)\ne1,
$$
所以所给两个剪切权字符不等。奇特征下，$t^2=u^2$ 当且仅当 $t=\pm u$。两个不同的非零点对的代表不满足这个条件，故对应偶基向量的共同剪切权各不相同。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

由定义，
$$
 (S\delta_0)(x)=\kappa q^{-1/2}\psi(x\cdot0)
              =\kappa q^{-1/2}\ne0
$$
对全部 $x$ 成立。因此若不变子空间含 $\delta_0$，经 $S$ 后含一个非零常值函数，利用各独立剪切权投影，便能提取全部偶基向量，不可能只含零点权空间。另一方面对 $e_t^+=\delta_t+\delta_{-t}$，
$$
 (Se_t^+)(0)=\kappa q^{-1/2}
   \big(\psi(0\cdot t)+\psi(0\cdot(-t))\big)
   =2\kappa q^{-1/2}\ne0 .
$$
若子空间含全部非零点对却不含零点权空间，便由此得到一个在零点非零的函数；再投影提取其平凡剪切权空间分量，即得到 $\delta_0$，矛盾。故这两种可能的非零真不变子空间都被 Fourier 作用排除。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

当 $q=3$、$\gamma_\psi=i$、$\eta(1)=1$ 时，式 (69.2) 给
$$
 \chi_\psi^+(L(1))=\frac{i\sqrt3+1}{2},\qquad
 \chi_\psi^-(L(1))=\frac{i\sqrt3-1}{2}.
$$
由于二在模三下非平方，$\eta(2)=-1$，Gauss 缩放得 $\gamma_{\psi_2}=-i$，故另两个分量的值为
$$
 \chi_{\psi_2}^+(L(1))=\frac{-i\sqrt3+1}{2},\qquad
 \chi_{\psi_2}^-(L(1))=\frac{-i\sqrt3-1}{2}.
$$
同一奇偶类型对应的两个特征标值不同，所以表示不可能同构。不同奇偶类型之间则由维数（分别为二与一）亦不等价。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

在 $\delta_0$ 上，$C_b$ 的相位在零点恰为一，因此 $C_b\delta_0=\delta_0$；坐标缩放满足 $D_a\delta_0=\eta(a)\delta_0$。这两类算子对应的矩阵生成下三角 Borel，故 $\mathbb C\delta_0$ 在其作用下具有对角乘法字符 $\eta$。于是
$$
 \operatorname{Hom}_{B_-}(\eta,\mathcal V^+)\ne0
 \quad\Longrightarrow\quad
 \operatorname{Hom}_G(\operatorname{Ind}_{B_-}^G\eta,\mathcal V^+)\ne0
$$
由 Frobenius 互反成立。由于偶分量不可约且有限群表示完全可约，它同构于该诱导表示的一个不可约分量。经上下 Borel 共轭，由 $\eta^{-1}=\eta$，该诱导表示同构于此前的二次主系列。

对于奇分量，全部剪切 $C_b$ 的共同固定空间为零：平凡剪切权只对应 $t=0$，而奇函数在零处为零。任意从由下三角 Borel 的对角乘法字符 $\chi$ 延拓的一维表示来的非零同态，其像必须被所有剪切固定，故不存在此类同态。由 Frobenius 互反得 $\operatorname{Hom}_G(\operatorname{Ind}_{B_-}^G\chi,\mathcal V^-)=0$；有限群复表示完全可约，所以若诱导表示含有等价的不可约分量，就会有非零投影同态，矛盾。上下三角 Borel 子群共轭并使对角参数取逆，而字符取逆遍历同一个字符群，故上三角 Borel 诱导的全部这类表示也不含奇 Weil 分量。

</div>

## 第七十章题解

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

$q^m=3^2=9$，所以两个空间的维数分别为
$$
 n_+=\frac{9+1}{2}=5,\qquad
 n_-=\frac{9-1}{2}=4.
$$
$R$ 在偶空间上为恒等算子，在奇空间上为负恒等算子。故偶行列式为一，奇行列式为 $(-1)^4=1$，所以 $d(R)=1$。由归一公式，
$$
 \mathcal U_\psi(-I_W)=d(R)^{-1}R=R,
$$
即在偶空间上作用为正一、奇空间上为负一。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

保持分解的算子在两个子空间上的限制分别为 $S_+,S_-$。对标量 $a\ne0$，
$$
 d(aS)=\frac{\det(aS_+)}{\det(aS_-)}
 =\frac{a^{r+1}\det S_+}{a^r\det S_-}
 =a\,d(S).
$$
因此对于同一射影类中的另一个实现 $aS$，
$$
 \frac{aS}{d(aS)}=\frac{aS}{a\,d(S)}=\frac{S}{d(S)} .
$$
此处维数差一使标量按一次幂进入行列式比，进而完全抵消，而不需要额外选择根。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

等式两端取迹，由迹的共轭不变性得到
$$
 1=\operatorname{tr}(SRS^{-1})=a\operatorname{tr}(R)=a.
$$
所以 $a=1$，原式即 $SR=RS$。若迹为零，则仅得 $0=a\cdot0$，无法确定 $a$。例如
$$
 R=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
 S=\begin{pmatrix}0&1\\1&0\end{pmatrix}
$$
满足 $SRS^{-1}=-R$ 且 $\operatorname{tr}R=0$。此例表明仅靠迹为零的等式无法排除标量负一。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

由 $d$ 的乘法性和标量缩放公式，
$$
 d(S_g)d(S_h)=d(S_gS_h)=d(c(g,h)S_{gh})
              =c(g,h)d(S_{gh}),
$$
故
$$
 c(g,h)=\frac{d(S_g)d(S_h)}{d(S_{gh})}.
$$
即乘子为一阶共链 $g\mapsto d(S_g)$ 的余边界。定义 $\mathcal U(g)=S_g/d(S_g)$，则
$$
 \mathcal U(g)\mathcal U(h)
 =\frac{c(g,h)S_{gh}}{d(S_g)d(S_h)}
 =\frac{S_{gh}}{d(S_{gh})}=\mathcal U(gh).
$$
所以归一化既唯一确定各射影类的实现，又使乘子成为平凡余循环。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

由 Heisenberg 表示不可约及 Schur 引理，两个实现仅相差标量，即 $S'=aS$，$a\ne0$。因此
$$
 1=d(S')=d(aS)=a\,d(S)=a ,
$$
得到 $a=1$ 与 $S'=S$。另一方面，由归一化定义，
$$
 d(\mathcal U_\psi(g))
 =d(d(S_g)^{-1}S_g)
 =d(S_g)^{-1}d(S_g)=1.
$$
故在每个辛变换的射影类内，该归一给出了唯一具有行列式比一的实现。

</div>

## 第七十一章题解

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

在 $\mathbb F_5$ 中，乘以二的置换固定零，并在非零元素上形成四循环
$$
 1\longmapsto2\longmapsto4\longmapsto3\longmapsto1,
$$
其符号为负一。在二维向量集上，$A=\operatorname{diag}(2,1)$ 固定第二坐标，并在各个第二坐标纤维上产生这一相同的置换；共有五个纤维，所以总符号为 $(-1)^5=-1$。由引理也可直接得到 $\det A=2$、$\eta(2)=-1$。归一公式 (71.4) 给
$$
 (\mathcal U_\psi(g_A)f)(t_1,t_2)
 =-f(3t_1,t_2),
$$
因为 $2^{-1}=3$ 在 $\mathbb F_5$ 中成立。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

记 $n_\pm=\dim V^\pm$、$m_\pm=\dim W^\pm$，以及 $S_\pm,T_\pm$ 为相应限制。张量积偶空间由两个同号张量子空间直和得到，所以它的行列式为
$$
 \det(S_+)^{m_+}\det(T_+)^{n_+}
 \det(S_-)^{m_-}\det(T_-)^{n_-}.
$$
奇空间由两个异号张量子空间的直和得到，其行列式为
$$
 \det(S_+)^{m_-}\det(T_-)^{n_+}
 \det(S_-)^{m_+}\det(T_+)^{n_-}.
$$
对两式取商并整理指数，得
$$
 d(S\otimes T)
 =d(S)^{m_+-m_-}d(T)^{n_+-n_-},
$$
这就是式 (71.6)。对于秩一函数空间 $V=W=\mathbb C^F$，奇偶维数差均为一，且 $d(\mathcal F_1)=\gamma$，所以
$$
 d(\mathcal F_2)=d(\mathcal F_1\otimes\mathcal F_1)=\gamma^2=\eta(-1).
$$

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

取坐标 $i$ 使 $t_i\ne0$。矩阵对角元素相等给 $u_i^2=t_i^2$，故 $(u_i-t_i)(u_i+t_i)=0$，由域无零因子可得 $u_i=\epsilon t_i$，其中 $\epsilon=1$ 或 $-1$。确定该符号后，利用第 $(i,j)$ 元素相等，
$$
 t_i t_j=u_i u_j=\epsilon t_i u_j .
$$
约去 $t_i\ne0$，得 $u_j=\epsilon t_j$ 对所有 $j$ 均成立（因为 $\epsilon^2=1$）。所以 $u=\epsilon t$，由一个非零坐标确定的符号同时适用于全部坐标。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

$q^m=9$，所以偶、奇空间维数分别为五与四。取秩一剪切 $B=\operatorname{diag}(1,0)$，式 (71.8) 的全空间迹为
$$
 q^{m-1}\sqrt q\,\gamma_\psi=3\sqrt3\,i .
$$
因此
$$
 \chi_\psi^+(l_B)=\frac{3\sqrt3\,i+1}{2},\qquad
 \chi_\psi^-(l_B)=\frac{3\sqrt3\,i-1}{2}.
$$
模三唯一非平方元素为二，$\eta(2)=-1$，故 $\psi$ 替换为 $\psi_2$ 时 Gauss 相位变为 $-i$，相应特征标值为 $(-3\sqrt3\,i+1)/2$ 与 $(-3\sqrt3\,i-1)/2$。同一奇偶类型的表示的特征标因此不同，故不等价。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

取 $Q_a f(t)=f(at)$，其逆为 $Q_{a^{-1}}$。由定义计算
$$
 Q_aT_{ax}Q_a^{-1}=T_x,\qquad
 Q_aM_{ay}^{\psi}Q_a^{-1}f(t)=\psi(a^2 y\cdot t)f(t).
$$
同时 $\rho_\psi(ax,ay,a^2z)$ 的标量因子为
$\psi(a^2(z+x\cdot y/2))$，因此
$$
 Q_a\rho_\psi(ax,ay,a^2z)Q_a^{-1}=\rho_{\psi_c}(x,y,z).
$$
映射 $(v,z)\mapsto(av,a^2z)$ 与所有辛自同构对易；所以对于任意辛变换 $g$，$Q_a\mathcal U_\psi(g)Q_a^{-1}$ 实现新模型中的 $\alpha_g$。又因 $Q_a$ 与反射对易，故它在两个奇偶子空间上的行列式分别与原算子一致，比值仍为一。第七十章证明满足上述归一条件的实现唯一，故它等于 $\mathcal U_{\psi_c}(g)$。该论证适用于任意辛变换，不依赖生成元的完备性。

</div>
