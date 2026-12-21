# 层论与层上同调

同一个空间上的局部数据可随开集改变。把数据限制到较小的开集、把相容的数据粘回去、检验两个截面是否在一点附近相同，这三种操作从连续函数出发就能做。层论把这些操作放在一起，为后续的全局截面与层上同调提供语言。

## 目录

1. [预层、层与粘合](01_presheaves_and_gluing.md)从函数限制建立预层，从重叠开集上的相等建立层条件。读完可分辨常值预层与局部常值函数层，并用匹配族检验它们。
2. [茎、芽与层空间](02_stalks_and_etale_spaces.md)构造邻域上的芽与茎，证明层态射的茎上同构判据，并实现集合值层与空间上局部同胚的对应。
3. [层化与阿贝尔群层](03_sheafification_and_abelian_sheaves.md)用局部代表构造层化，证明逐茎正合判据。
4. [推前、逆像与开嵌入](04_direct_and_inverse_images.md)建立像函子与伴随，计算边界处的直接像和零延拓。
5. [环层、模层与线丛](05_ringed_spaces_tensor_and_line_bundles.md)构造层张量、内部 Hom 和环化空间上的拉回，用转移函数装配圆周上的实线丛。
6. [全局截面与导出全局截面](06_global_sections_and_derived_sections.md)构造内射分解和长正合列，从圆周的角变量得到一个非零连接类。
7. [松弛层与无环分解](07_acyclic_resolutions.md)证明松弛层无环，构造 Godement 分解并计算实直线开集上的局部常值层。
8. [Čech 复形与比较](08_cech_complexes_and_comparison.md)证明有限无环覆盖上的比较定理，完成圆周两弧覆盖的上同调计算。
9. [导出推前与 Leray 谱序列](09_derived_pushforward_and_leray.md)构造推前的高次层及其茎公式，用 Godement 双复形得到 Leray，并检验有限张覆盖的退化。
10. [仿射模层与射影直线](10_affines_and_projective_line.md)证明仿射模层的无环性，计算射影直线线丛的零次和一次上同调。
11. [Grothendieck 站点](11_grothendieck_sites.md)把覆盖改用筛描述，证明覆盖族判据与两次 plus 的层化。
12. [下降与站点比较](12_descent_and_comparison.md)用连续满射计算可表层的粘合，证明稠密全子范畴上的比较定理。
13. [几何态射与空间值下降](13_geometric_morphisms_and_space_valued_descent.md)证明层化保持有限极限，检验基变换比较，利用线丛的同构数据进入空间值下降。

[习题解答](SOLUTIONS.md)逐题给出计算与论证。用 [阅读清单](book.json) 打开本册，可在题面与解答之间往返。

## 阅读入口

开篇需要读者会用开集、子空间、积拓扑和连续映射，并能操作集合的等价关系与商集。进入阿贝尔群层时使用核、余核和正合列，计算上同调时使用上链复形。可沿第六至八章从内射分解读到有限覆盖计算。

| 要核对的结果 | 证明位置 |
| --- | --- |
| 层条件的等化子写法与空覆盖 | [匹配族与等化子](01_presheaves_and_gluing.md#12-匹配族与等化子) |
| 连续函数层与常值预层的两个粘合问题 | [点态粘合](01_presheaves_and_gluing.md#13-点态粘合) · [常值数据与局部常值数据](01_presheaves_and_gluing.md#14-常值数据与局部常值数据) |
| 茎的构造及其滤过余极限性质 | [限制到共同邻域](02_stalks_and_etale_spaces.md#21-限制到共同邻域) |
| 层态射的茎上同构判据 | [在茎上检验态射](02_stalks_and_etale_spaces.md#22-在茎上检验态射) |
| 集合值层与局部同胚的对应 | [把芽组成空间](02_stalks_and_etale_spaces.md#23-把芽组成空间) · [从空间取回截面](02_stalks_and_etale_spaces.md#24-从空间取回截面) |
| 内射分解、无环分解与长正合列 | [内射层](06_global_sections_and_derived_sections.md#61-足够多的内射层) · [长正合列](06_global_sections_and_derived_sections.md#63-长正合列) · [无环分解](07_acyclic_resolutions.md#72-godement-分解与无环计算) |
| 有限无环覆盖的 Čech 比较与圆周计算 | [比较定理](08_cech_complexes_and_comparison.md#83-比较到导出全局截面) · [两个开弧](08_cech_complexes_and_comparison.md#84-两个开弧的计算) |
| Leray、仿射无环性与射影直线 | [Leray](09_derived_pushforward_and_leray.md#92-两种过滤的总复形) · [仿射无环性](10_affines_and_projective_line.md#104-仿射无环性) · [线丛计算](10_affines_and_projective_line.md#105-用两张仿射图计算线丛) |
| 站点层化、比较与空间值下降 | [两次 plus](11_grothendieck_sites.md#113-沿覆盖细化做层化) · [比较定理](12_descent_and_comparison.md#123-稠密全子范畴上的比较) · [空间值下降](13_geometric_morphisms_and_space_valued_descent.md#134-空间值截面的下降条件) |

过渡到一般站点时，覆盖由指定的态射族或覆盖筛给出，匹配条件仍在重叠上比较限制。 [《范畴论》第十四章](https://github.com/glenzli/math-library/blob/0decbf8/books/category-theory/14_sites_sheaves_and_topoi.md) · [《凝聚数学讲义》卷一第一章](https://github.com/glenzli/math-library/blob/0decbf8/books/condensed-mathematics/volume-1/01_sites_and_sheaves.md)
