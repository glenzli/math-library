# 同调代数 Lean 核对

来源为《同调代数》固定修订 3bb707c9eda2c58e8adda713fac856dd5270d748。已核对第 4、6、7 章的选定对象，使用 Lean 4.29.1 和 Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。[逐对象来源索引](SOURCE_INDEX.jsonl)

下表记录首批验收结果。累计结果见末节。

| 章节 | 完整复用 Mathlib | 完整匹配且有新证明 | 部分匹配 | 待实现 |
| --- | ---: | ---: | ---: | ---: |
| 4 投射与内射分解 | 3 | 1 | 1 | 0 |
| 6 Ext 与扩张 | 0 | 0 | 4 | 0 |
| 7 Tor 与平坦分解 | 0 | 2 | 3 | 1 |
| 合计 | 3 | 3 | 8 | 1 |

首批六道进入索引的习题各附独立题解定位，其中三份题解结论已匹配，其余三份为部分匹配。覆盖单位为索引中的教材对象。

[循环整数模与两项分解](IntegerResolutions.lean) 使用实际的 Mathlib 左导出函子和 Ext。任意非零模数的乘法与约化组成短正合列。两项投射分解定理给出从第一个左导出函子到映射核的同构，并计算两个方向的整数 Tor。模六乘四的循环为 $0,3$，模四乘六的循环为 $0,2$，两份导出张量结果均加法同构于 $\mathbb Z/2$。无挠情形的消失和循环模的非平坦性也由这一计算得到。第一个 Ext 的自系数结果由短正合列的连接箭头给出，另核对了整系数扩张类非零。

[平坦因子的正次消失](FlatModules.lean) 在交换环的模范畴，对平坦第一因子的第二变量导出及平坦第二因子的第一变量导出，分别证明正次数 Tor 消失。证明把一个已存在的投射分解逐次张量并保持正合。

## 尚待对应的原文断言

命题 6.4 的 Mathlib 维数谓词从 Ext 消失定义。由有限分解定义的两种维数与该谓词的通用比较，仍在部分匹配中。练习 6.2 的上链连接与练习 6.4 的内射分解见各自小节。定理 7.3 的一般平衡同构和平坦替代、推论 7.4 的两变量长正合列、命题 7.5 的任意长度判据列在索引中。非交换环的右模与左模混合张量保留原文类型。

## 来源身份与验证

Math Workspace 0.16.0 对固定修订的原样书册运行了隔离的 prepare 和 lean verify，识别到的原生 h-* 为零。正文用登记定位符、原标题及原字节行区间标识。习题与题解分别保留原 data-mb-exercise、data-mb-solution 和配对身份。file_sha256 计算整份原文件，sha256 计算保留行尾的闭行区间。

两个 Lean 模块的目标编译都把 .olean 输出到临时目录。从固定 Git 修订重读取所有原文并核对双 SHA，再加载这两个模块和相应 Mathlib 模块重放 #check 及 #print axioms。验证涵盖索引中的声明和两个文件的全部公开声明。传递公理限于 propext、Classical.choice 与 Quot.sound。

在 formalization/ 可从已有的 Mathlib 编译缓存重现模块检查。

~~~sh
homological_output=$(mktemp -d)
homological_dependencies=$(lake env printenv LEAN_PATH)
homological_module_dir="$homological_output/MathLibrary/HomologicalAlgebra"
mkdir -p "$homological_module_dir"
for homological_module in FlatModules IntegerResolutions CyclicModules CyclicPushout CyclicTotalComplex CyclicInjectiveResolution DualNumberExt CyclicExtConnecting DualNumberYoneda PolynomialCyclicTor AugmentedComparison CyclicTorConnecting IntegerSmithTor IntegerSmithExt IntegerSmithPushout UniversalCoefficientShear; do
  LEAN_PATH="$homological_output:$homological_dependencies" lean --root="$PWD" \
    -o "$homological_module_dir/$homological_module.olean" \
    "MathLibrary/HomologicalAlgebra/$homological_module.lean" || exit
done
~~~

## 循环模的核、余核与导出函子

[CyclicModules.lean](CyclicModules.lean) 延用同一教材修订和两项自由分解。第二批新增两个完整的正文计算，以及一道分别标注题面和题解缺项的习题。第二批验收时共登记 18 个来源对象，其中 3 个完整复用 Mathlib，5 个包含新增证明并完整匹配，9 个部分匹配，1 个待实现。七份已登记题解中，三份结论已匹配，四份部分匹配。

第 6.4 节开头的三式在任意整数系数模上实现。零次的同态由生成元的像决定。一次以投射分解中次数一的映射在 1 的取值为坐标，Mathlib 的循环构造与零类判据给出余核 $B/mB$。高次由分解的长度界消失。练习 6.1 的两个阶三循环群已核对，其中同态由值取 $[3]_9$ 的映射生成。练习 6.1 的扩张与呈示见下节。

第 7.4 节第一段的整数计算在 Mathlib 的导出张量对象中实现。设 $g=\gcd(m,n)$。次数一的乘法核由 $[n/g]_n$ 生成，次数零的余核由模 $g$ 约化给出，高次数借助同一分解的零项判定。两种一次 Tor 分别通过各自的分解计算。后续双复形的具体增广坐标见末节。第 7.5 节的矩阵、Smith 化简与 Tor 连接见末节。

复核第二批时，从固定修订读取原文并检验双 SHA。把上面生成的临时输出目录置于 LEAN_PATH 首位，加载索引声明所在模块并逐条重放 #check 与 #print axioms。

## 练习 6.1 的推出扩张

[CyclicPushout.lean](CyclicPushout.lean) 给出整数乘 $m$ 沿模 $n$ 约化的实际推出，中项为 $\mathbb Z/(mn)$。把 $p$ 取为该中项的 $[1]_{mn}$，把 $e$ 取为 $[1]_n$ 的像，则 $mp=e$ 且 $ne=0$。检验泛性质时，任取一个交换余锥，关系迫使自由生成元的像被 $mn$ 消去，所以从 $\mathbb Z/(mn)$ 唯一下降。对非零 $m$，箭头 $[b]_n\mapsto[mb]_{mn}$ 和 $[a]_{mn}\mapsto[a]_m$ 组成短正合列。

取 $m=6$、$n=9$ 得到题解中的模五十四中项和阶五十四生成元。扩张类是整数循环列沿系数约化推出的类，关系生成元在这一约化下取 $[1]_9$。模九乘六的像不含 $[1]_9$，所以实际 Ext 类非零。这里沿用了教材的推出坐标。它与第二批投射分解坐标之间的符号比较仍待核对。

练习 6.1 和配对题解沿用原定位与哈希，完成状态已回填。第三批验收时共登记 18 个来源对象，其中 3 个完整复用 Mathlib，6 个包含新增证明并完整匹配，8 个部分匹配，1 个待实现。七份登记题解中，四份结论已匹配，三份部分匹配。

## 第 7.4 节的总复形与增广符号

[CyclicTotalComplex.lean](CyclicTotalComplex.lean) 对两项整数分解的具体总复形给出有符号的微分和实际循环商。以 $u,v$ 为一次基，设 $g=\gcd(m,n)$。一次循环由 $c=-(m/g)u+(n/g)v$ 生成，二次微分把标准生成元送到 $gc$，所以循环商为 $\mathbb Z/g$。到第二变量分解的增广保留 $v$ 的系数，得到 $[n/g]_n$。到第一变量分解的增广保留 $u$ 的系数，得到 $[-m/g]_m$。将这两个坐标与第二批各自的乘法核同构复合，可读回两端的实际 Tor 对象。

本段计入第 7.4 节第二段，固定源只取第 79 行。一般平衡同构及采用任意平坦分解的比较仍待对应。第四批验收时共登记 19 个来源对象，其中 3 个完整复用 Mathlib，7 个包含新增证明并完整匹配，8 个部分匹配，1 个待实现。七份登记题解中，四份结论已匹配，三份部分匹配。

## 练习 6.4 的有理数模整数内射分解

[CyclicInjectiveResolution.lean](CyclicInjectiveResolution.lean) 用 Mathlib 的单位周期 AddCircle 表示 $D=\mathbb Q/\mathbb Z$，沿用可除群的内射性。模 $m$ 的类 $[a]_m$ 映到 $[a/m]$，乘 $m$ 在 $D$ 上满射，核由阶为 $m$ 的 $[1/m]$ 生成。这条短正合列给出次数二及以上为零的内射分解。

与第一批的投射分解合用，取自系数 $\operatorname{Ext}^1_{\mathbb Z}(\mathbb Z/m,\mathbb Z/m)$ 中对应 $[1]_m$ 的非零元素。假设投射维数或内射维数为零，都会迫使这同一个元素为零，所以 $m\ge2$ 时两种维数均为一。

练习 6.4 和配对题解保留原定位与双 SHA，结论已匹配。第五批验收时共登记 19 个来源对象，其中 3 个完整复用 Mathlib，8 个包含新增证明并完整匹配，7 个部分匹配，1 个待实现。七份登记题解中，五份结论已匹配，两份部分匹配。

## 练习 6.3 的对偶数 Ext 与 Hom

[DualNumberExt.lean](DualNumberExt.lean) 以 Mathlib 的对偶数表示 $R=k[\epsilon]/(\epsilon^2)$，把 $k$ 视为通过常数项作用的余系数模。逐次乘 $\epsilon$ 的核与像都是 $\epsilon R$，配上零次的常数项增广给出真正的周期投射分解。

应用 $\operatorname{Hom}_R(-,R)$ 时，在每项自由生成元 $1$ 上取值，把预合成微分化为乘 $\epsilon$。每个正次循环因而是余边界。零次的取值为 $\epsilon$ 的倍数，取其系数给出到 $k$ 的线性同构。复核覆盖题面与配对题解。正文中对偶数自扩张及其幂见末节。

第六批验收时共登记 20 个来源对象，其中 3 个完整复用 Mathlib，9 个包含新增证明并完整匹配，7 个部分匹配，1 个待实现。八份登记题解中，六份结论已匹配，两份部分匹配。

## 练习 6.2 的上链连接

[CyclicExtConnecting.lean](CyclicExtConnecting.lean) 以 $1$ 的取值为投射分解上 Hom 的坐标，得到乘 $m$ 的两项上链。系数短正合列逐次给出上链短正合列。表示恒等的零次循环是整数约化，提升取整数恒等。其微分为乘 $m$，沿首箭头的前像还是整数恒等。Mathlib 的上链连接公式把这个前像送到次数一的同调，在模 $m$ 约化坐标中是 $[1]_m$。结论使用第二批的投射分解 Ext 余核坐标。

教材上链坐标与 Mathlib 映射锥扩张类之间的符号比较仍待核对。第七批验收时共登记 20 个来源对象，其中 3 个完整复用 Mathlib，10 个包含新增证明并完整匹配，6 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。

## 第 6.4 节的对偶数自扩张与 Yoneda 幂

[DualNumberYoneda.lean](DualNumberYoneda.lean) 取 $R=k[\epsilon]/(\epsilon^2)$ 的实际短正合列 $0\to k\to R\to k\to0$。左箭头送 $1$ 到 $\epsilon$，右箭头是常数项。每次拼接在接缝处复合这两个箭头，得到原周期分解的乘 $\epsilon$。最高关系模取纯 $\epsilon$ 的系数，送 $\epsilon$ 到 1。应用 $\operatorname{Hom}_R(-,k)$ 后所有微分为零。

设 $e$ 是这条短正合列的 Ext 类。若 $e=0$，余系数的恒等必须沿常数项箭头提升。从余系数到正则模的任何同态在 1 上的值都在 $\epsilon R$，其常数项为零，与恒等的取值矛盾。正次右复合 $e$ 后若得到零，协变 Ext 正合要求原类来自 $\operatorname{Ext}^n_R(k,R)$，该群已在练习 6.3 中核对为零。因此从同一个 $e$ 逐次复合得到的所有 $e^n$ 均非零。

固定来源仅登记第 130 行的具体周期例。第八批验收时共登记 21 个来源对象，其中 3 个完整复用 Mathlib，11 个包含新增证明并完整匹配，6 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。

## 第 7.4 节的多项式幂商

[PolynomialCyclicTor.lean](PolynomialCyclicTor.lean) 在 $R=k[t]$ 上指定分解第一项 $R/(t^a)$，对应 Mathlib 的第一变量 Tor。令 $d=\min(a,b)$ 与 $c=\max(0,b-a)$。实际一次 Tor 通过乘 $t^a$ 的核与 $R/(t^d)$ 作 $R$ 线性比较。其逆坐标在核中送 $[p]$ 到 $[t^c p]$。生成元 $[t^c]$ 的湮没理想是 $(t^d)$。

实际张量由张量函子保持呈示余核，将 $R/(t^b)$ 再模去乘 $t^a$ 的像，所得商是 $R/(t^d)$。次数二及以上的导出张量在这条两项分解上消失。固定来源仅登记第 81–87 行的多项式例。

第九批验收时共登记 22 个来源对象，其中 3 个完整复用 Mathlib，12 个包含新增证明并完整匹配，6 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。

## 定理 4.4 的增广比较

[AugmentedComparison.lean](AugmentedComparison.lean) 以通往零次单项复形的链映射表示 $Q_\bullet\to N$ 的增广。目标的假设是增广满、$Q_1\to Q_0\to N$ 正合及各正次数正合。先沿 $Q_0\to N$ 提升 $P_0\to M\to N$。此后，前一步交换关系使 $P_n\to P_{n-1}\to Q_{n-1}$ 落入相应的核，由 $P_n$ 的投射性选出下一分量。所得链映射在增广上给出原来的 $M\to N$。

对两个同增广的链映射，令 $u$ 为其差。$u_0$ 沿 $Q_1\to\ker(Q_0\to N)$ 提升。在正次数，递推等式使 $u_n-h_{n-1}d_n^P$ 落入 $\ker d_n^Q$，由此构造链同伦的下一分量。验证还取 $\mathbb{Z}/2$ 集中在次数零、增广为恒等的目标，检查次数零确实非投射且仍可应用比较提升。

定理 4.4 的固定范围为第 34–51 行。第十批验收时共登记 22 个来源对象，其中 3 个完整复用 Mathlib，13 个包含新增证明并完整匹配，5 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。

## 例 7.1 的循环 Tor 连接

[CyclicTorConnecting.lean](CyclicTorConnecting.lean) 对 $n\ge1$ 固定左循环模 $\mathbb Z/n$ 的两项整数自由分解，并把它与右侧变量的短正合列逐次张量。在两个自由项中，右单位同构把各列识别为原短正合列；各更高项为零，所以得到实际复形的短正合列。

一次循环 $[1]_n$ 提升为中间的 $1$，微分是 $n$，沿左箭头的前像仍为 $1$。Mathlib 的链连接把该前像送入左端的零次同调。通过左分解比较读取实际一次 Tor，再用零次增广读取实际张量 $\mathbb Z\otimes_{\mathbb Z}\mathbb Z/n$。在两端的 $\mathbb Z/n$ 坐标中，连接是恒等。下一张量箭头为零，所以此处正合。改换分解方向的符号由第 7.4 节总复形的两个具体增广给出，两侧模数均为 $n$ 时分别得到 $[1]_n$ 和 $[-1]_n$。

固定来源为第 89–96 行。第十一批验收时共登记 23 个来源对象，其中 3 个完整复用 Mathlib，14 个包含新增证明并完整匹配，5 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。

## 第 7.5 节的整数矩阵 Tor 与张量

[IntegerSmithTor.lean](IntegerSmithTor.lean) 把 $M$ 取为矩阵 $A$ 的实际像商，验证 $A$ 单射及 $UAV=\operatorname{diag}(2,6)$，从而得到两项自由分解。取第一变量分解计算 Mathlib 的实际 Torʹ。张量与直积分配，把一次微分识别为系数模上的同一个矩阵。关系项从旧坐标到新坐标用 $V^{-1}$，生成元项用 $U$，所以一次核分成 $N[2]\oplus N[6]$，实际张量分成 $N/2N\oplus N/6N$。

模六的两个旧关系循环是 $(3,0)$ 和 $(-2,1)$，分别有阶二与阶六并生成一次核。沿系数短正合列提升到整数对，$A$ 分别作用为 $6(1,2)$ 与 $6(0,-1)$。链连接把相应左端前像送入零次同调，再经分解增广和张量右单位得到呈示余核中的 $[(1,2)]$ 与 $[(0,-1)]$。施加 $U$ 后分别得到 $(1,0)$ 与 $(0,1)$。

固定范围为第 100–115 行。第 117–124 行的 Hom 与 Ext 计算见下节。第十二批验收时共登记 24 个来源对象，其中 3 个完整复用 Mathlib，15 个包含新增证明并完整匹配，5 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。

## 第 7.5 节的行泛函与一次 Ext

[IntegerSmithExt.lean](IntegerSmithExt.lean) 沿用同一整数呈示和两项投射分解。对系数模 $N$，一个行泛函由两个标准生成元的值决定。次数零的坐标是 $\mu U^{-1}$，次数一的坐标是 $\lambda V$。因此旧坐标的上链微分 $\mu\mapsto\mu A$ 在新坐标中逐分量乘 $2$ 和 $6$。

通过呈示的余核泛性质，核中的新坐标与实际 $\operatorname{Hom}(M,N)$ 相互对应。对实际 $\operatorname{Ext}^1(M,N)$，分解上的每个关系泛函给出一个类，零类恰来自生成元上的泛函。于是 Ext 对应两个分量余核。给旧关系行 $(1,0)$ 乘 $V$ 得到 $(1,-2)$，模六系数下对应 $([1]_{N/2N},[-2]_{N/6N})$。第一分量非零；加入旧坐标的余边界后整个 Ext 类保持不变。

固定范围为第 117–124 行。第 126 行的推出扩张见下节。第十三批验收时共登记 25 个来源对象，其中 3 个完整复用 Mathlib，16 个包含新增证明并完整匹配，5 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。

## 第 7.5 节的推出扩张及符号

[IntegerSmithPushout.lean](IntegerSmithPushout.lean) 把推出实现为 $(N\oplus Q_0)/\operatorname{im}(-\lambda,A)$，验证泛性质以及到实际呈示余核 $M$ 的短正合列。沿 $U^{-1}$ 选生成元的提升。在旧关系上用 $V$ 取值，得到 $2f_1=\bar1$ 与 $6f_2=\overline{-2}$。第一生成元的任意提升都有二倍 $\bar1+2b$，在模六中非零。因此该扩张不分裂。

固定 Mathlib 版本的定锥三角用负投影作第三箭头。两项分解到定锥的提升保留正的关系分量。比较局部化后的两条屋顶，原呈示短正合列的 $\operatorname{extClass}$ 等于 $-\operatorname{extMk}(\mathrm{id}_{Q_1})$。沿 $\lambda$ 推出后，实际 $\operatorname{extClass}$ 等于 $-\operatorname{oldFunctionalClass}$。取负回到教材的行代表，沿原来的 $V$ 换基得到 $([1]_{N/2N},[-2]_{N/6N})$。实际类非零，模六第二分量区分这两个带符号的类。

固定范围为第 126 行。后续凝聚转接仍待对应。第十四批验收时共登记 26 个来源对象，其中 3 个完整复用 Mathlib，17 个包含新增证明并完整匹配，5 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。

## 第 7.7 节的泛系数非自然分裂反例

在同一个两项整数链复形中，`e` 的微分为 `mg`，`f` 的微分为零。链自同构把 `e` 送到 `e+f`，固定 `f` 与 `g`，在所有整数同调对象上为恒等。整数 Hom 上链复形使用 Mathlib 已有的线性 Yoneda，由逐次预复合给出。一次上同调以在 `e` 上取值的模 m 类和在 `f` 上的整数值作坐标，拉回作用为 $(a,b)\mapsto(a+b,b)$。右箭头由在整数循环上的限制给出，确实落在 $\operatorname{Hom}(H_1(C),\mathbb{Z})$。当 $m\ge2$ 时，读数 $b=1$ 的每个提升都被剪切移动。

模 m 系数走实际的逐次张量，所有微分均为零，剪切在一次同调上作用为 $(a,b)\mapsto(a,b+a)$。到 $H_0(C)$ 的两项自由分解的链投影保留 `e` 并丢去 `f`，它在零次同调上保持模 m 坐标。张量后沿此链投影和左导出比较得到到实际 $\operatorname{Tor}_1$ 的右箭头，恰读 `e` 的系数。读数 $a=1$ 的每个提升同样被移动。两个右箭头均满，在这条链自同构下相容，因此都没有相容截面。[Lean 源码](UniversalCoefficientShear.lean)

固定范围为第 181–183 行。一般泛系数短正合列和一般分裂存在性仍为外部输入。第十五批验收时共登记 27 个来源对象，其中 3 个完整复用 Mathlib，18 个包含新增证明并完整匹配，5 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。

## 第 12.1 节的循环群周期分解与群上同调

固定生成元 $g$，以 `∀ x, x ∈ Subgroup.zpowers g` 表达生成条件。Mathlib 的 `Rep.FiniteCyclicGroup.resolution` 在同一个 $g$ 上取左正则表示的周期分解。$g$ 的阶等于群基数，$g^i$ 逐一枚举群元，所以范数正是教材的 $\mathcal N=\sum_{i=0}^{m-1}g^i$。在群环模等价下，左正则表示是秩一自由左模，群元作用是左乘。实际分解在奇数源次数用 $g-1$，正偶数源次数用 $\mathcal N$，零次增广逐值等于系数和。Mathlib 给出核增广、核差分和核范数的三组像公式。范数的逐值公式 $\mathcal N x=\varepsilon(x)\mathcal N$ 同时把范数像识别为 $\mathbb Z\mathcal N$。固定范围为第 7–19 行。

`groupCohomologyIsoExt` 将实际群上同调与平凡表示作首变量的 Ext 识别。在隔离 Lean 探针中，群环的范畴等价把同一周期分解运到 $\operatorname{ModuleCat}(\mathbb Z[G])$。全忠实 Hom 同构逐次保持预复合，经同调与 `ProjectiveResolution.isoExt` 得到 `Ext ℤ (ModuleCat (MonoidAlgebra ℤ G)) n` 在相应模上的对象。这个比较由现有接口组合在隔离探针中验证。秩一自由项的 Hom 以在单位元取值识别为系数模。零次是 $M^G=\ker(g-1)$。正奇数次是 $\ker\mathcal N/(g-1)M$，正偶数次是 $\ker(g-1)/\mathcal NM$。奇偶两种商的代表判据也已直接核对。固定范围为第 21–31 行。

累计 29 个来源对象，其中 5 个完整复用 Mathlib，18 个包含新增证明并完整匹配，5 个部分匹配，1 个待实现。八份登记题解中，七份结论已匹配，一份部分匹配。第 33 行的平凡系数特化及第 35 行起的 Yoneda 乘积留待对应。
